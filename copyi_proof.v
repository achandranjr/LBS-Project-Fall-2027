(* Partial correctness of libgmp's __gmpn_copyi (amd64 lift).
   mpn_copyi(rp, up, n) copies n 8-byte limbs from up to rp.
   Arguments: RDI = rp, RSI = up, RDX = n. *)
Require Import Picinae_amd64.
Require Import libgmp_so_10_5_0___gmpn_copyi_amd64.
From Stdlib Require Import NArith Lia.
Import X64Notations.
Open Scope N.

(* Stepping stops at the RET. *)
Definition copyi_exit (t:trace) :=
  match t with (Addr a,_)::_ => match a with
  | 0x15b1e2 => true
  | _ => false
  end | _ => false end.

(* m = memory on entry, rp/up/n = the three arguments. *)
Definition copyi_invs (m rp up n : N) (t:trace) :=
  match t with (Addr a,s)::_ => match a with

  (* entry *)
  | 0x15b186 => Some (s V_MEM64 = m /\ s R_RDI = rp /\ s R_RSI = up /\ s R_RDX = n)

  (* loop head: k limbs copied, at least 4 left *)
  | 0x15b190 => Some (exists k,
      s V_MEM64 = setmem 64 LittleE (8*k) m rp (getmem 64 LittleE (8*k) m up) /\
      s R_RSI = up + 8*k /\
      s R_RDI = (rp + 8*k) ⊖ 8 /\
      s R_RDX = n - k - 4 /\
      k + 4 <= n)

  (* tail start: 0-3 limbs left, RDX has underflowed *)
  | 0x15b1bc => Some (exists k,
      s V_MEM64 = setmem 64 LittleE (8*k) m rp (getmem 64 LittleE (8*k) m up) /\
      s R_RSI = up + 8*k /\
      s R_RDI = (rp + 8*k) ⊖ 8 /\
      s R_RDX = 2^64 - (4 - (n-k)) /\
      k <= n /\ n - k < 4)

  (* between the 1-limb and 2-limb copies: 0 or 2 left *)
  | 0x15b1cf => Some (exists k,
      s V_MEM64 = setmem 64 LittleE (8*k) m rp (getmem 64 LittleE (8*k) m up) /\
      s R_RSI = up + 8*k /\
      s R_RDI = (rp + 8*k) ⊖ 8 /\
      s R_RDX = 2^31 - 2 + (n-k)/2 /\
      k <= n /\ (n - k = 0 \/ n - k = 2))

  (* postcondition, at the RET *)
  | 0x15b1e2 => Some (s V_MEM64 = setmem 64 LittleE (8*n) m rp (getmem 64 LittleE (8*n) m up))

  | _ => None
  end | _ => None end.


Lemma copy_one_limb : forall m rp up k,
  setmem 64 LittleE 8
    (setmem 64 LittleE (8*k) m rp (getmem 64 LittleE (8*k) m up))   (* M: k limbs copied *)
    (rp + 8*k)                                                       (* where limb k goes *)
    (getmem 64 LittleE 8 m (up + 8*k))                               (* limb k, read from original m *)
  = setmem 64 LittleE (8*(k+1)) m rp (getmem 64 LittleE (8*(k+1)) m up).  (* k+1 limbs copied *)
Proof.
  intros. rewrite setmem_merge. replace (8*(k+1)) with (8*k + 8) by lia. rewrite getmem_split. rewrite N.mod_small. reflexivity. apply getmem_bound.  
Qed. 

Lemma read_unchanged : forall m rp up n k j,
  (rp <= up \/ rp >= up + 8*n) ->        (* your precondition *)
  rp + 8*n < 2^64 ->
  up + 8*n < 2^64 ->
  k <= j ->                              (* limb j hasn't been copied yet *)
  j < n ->                               (* limb j is inside the source array *)
  getmem 64 LittleE 8
    (setmem 64 LittleE (8*k) m rp (getmem 64 LittleE (8*k) m up))   (* M *)
    (up + 8*j)
  = getmem 64 LittleE 8 m (up + 8*j).
Proof.
  intros. apply getmem_noverlap. unfold overlap. intro. destruct H4 as (i & j0 & I & J0 & E). rewrite N.mod_small in E. rewrite N.mod_small in E. lia. lia. lia.
Qed.

Theorem copyi_partial_correctness:
  forall s t s' x' m rp up n
         (ENTRY: startof t (x',s') = (Addr 0x15b186, s))
         (MDL: models x64typctx s)
         (* start state: proves the entry invariant *)
         (MEM: s V_MEM64 = m) (RP: s R_RDI = rp) (UP: s R_RSI = up) (LEN: s R_RDX = n)
         (* precondition *)
         (OVERLAP: rp <= up \/ rp >= up + 8*n)
         (RPB: rp + 8*n < 2^64)
         (UPB: up + 8*n < 2^64),
  satisfies_all libgmp_so_10_5_0___gmpn_copyi_amd64
                (copyi_invs m rp up n) copyi_exit ((x',s')::t).
Proof.
  (*base case*)
  intros. apply prove_invs. simpl. rewrite ENTRY. x64_step. repeat split; assumption. 

  (*inductive cases*)
  intros. 
  erewrite startof_prefix in ENTRY; try eassumption. eapply models_at_invariant; try eassumption. 
  apply welltyped. intro MDL1. clear - PRE MDL1 OVERLAP RPB UPB. 

  (* case: entry -> loop head or under 4 left *)
  destruct_inv 64 PRE. destruct PRE as (MEM & RDI & RSI & RDX).

  x64_step. x64_step. x64_step. 
  
  (* n < 4: loop skipped -> under 4 left *)
  exists 0. psimpl. repeat split; (eassumption || lia). 
  (* n >= 4 -> loop head *)
  exists 0. psimpl. repeat split; (eassumption || lia).

  
  (* case: loop head -> one pass copies 4 limbs *)
  destruct PRE as (k & MEM & RSI & RDI & RDX & K).
  x64_step. x64_step. x64_step. x64_step. x64_step. x64_step. x64_step. 
  x64_step. x64_step. x64_step. x64_step. x64_step. 

  (* fewer than 4 left after this pass: loop exits -> under 4 left *)
  
  exists (k+4). psimpl. repeat split; try (eassumption || lia). 
  replace (8+rp+8*k) with (rp + 8*(k+1)) by lia. 
  replace (k+2) with (k+1+1) by lia.
  rewrite !(read_unchanged m rp up n) by lia. 
  rewrite !(copy_one_limb m rp up). 
  replace (8 + up + 8*k) with (up + 8*(k+1)) by lia. 
  replace (16 + up + 8*k) with (up + 8*(k+1+1)) by lia. 
  replace (24 + up + 8*k) with (up + 8*(k+1+1+1)) by lia. 
  rewrite !(read_unchanged m rp up n) by lia.
  rewrite copy_one_limb. 
  replace (8 + rp + 8*k) with (rp + 8*(k+1)) by lia. 
  replace (16 + rp + 8*k) with (rp + 8*(k+1+1)) by lia. 
  replace (24 + rp + 8*k) with (rp + 8*(k+1+1+1)) by lia. 
  rewrite copy_one_limb. 
  rewrite copy_one_limb.
  replace (k+4) with (k+1+1+1+1) by lia.
  reflexivity.  

  (* 4 or more still left: back edge -> loop head *)
  exists (k+4). psimpl. repeat split; try (eassumption || lia). 
  replace (8+rp+8*k) with (rp + 8*(k+1)) by lia. 
  replace (k+2) with (k+1+1) by lia.
  rewrite !(read_unchanged m rp up n) by lia. 
  rewrite !(copy_one_limb m rp up). 
  replace (8 + up + 8*k) with (up + 8*(k+1)) by lia. 
  replace (16 + up + 8*k) with (up + 8*(k+1+1)) by lia. 
  replace (24 + up + 8*k) with (up + 8*(k+1+1+1)) by lia. 
  rewrite !(read_unchanged m rp up n) by lia.
  rewrite copy_one_limb. 
  replace (8 + rp + 8*k) with (rp + 8*(k+1)) by lia. 
  replace (16 + rp + 8*k) with (rp + 8*(k+1+1)) by lia. 
  replace (24 + rp + 8*k) with (rp + 8*(k+1+1+1)) by lia. 
  rewrite copy_one_limb. 
  rewrite copy_one_limb.
  replace (k+4) with (k+1+1+1+1) by lia.
  reflexivity. 

  (* case: under 4 left -> after 1-limb copy *)
  destruct PRE as (k & MEM & RSI & RDI & RDX & K & K4). 
  assert (R: n - k = 0 \/ n - k = 1 \/ n - k = 2 \/ n - k = 3) by lia.
  destruct R as [R|[R|[R|R]]]; rewrite R in RDX; psimpl in RDX.
  1-4: repeat x64_step. 

  (* 0 left, 1-limb copy runs: impossible *)
  vm_compute in BC. discriminate. 
  (* 0 left, 1-limb copy skipped *)
  exists k. repeat split; try assumption. 2: rewrite R. 2: left; reflexivity. rewrite R. reflexivity.

  (* 1 left, 1-limb copy runs *)
  vm_compute in BC.  exists (k+1). repeat split; try (assumption || lia). 
  rewrite (read_unchanged m rp up n) by lia. rewrite copy_one_limb. reflexivity. 
  rewrite N.sub_add_distr, R. reflexivity. 

  (* 1 left, 1-limb copy skipped: impossible *)
  vm_compute in BC. discriminate.

  (* 2 left, 1-limb copy runs: impossible *)
  vm_compute in BC. discriminate.

  (* 2 left, 1-limb copy skipped *)
  vm_compute in BC. exists k. repeat split; try assumption. rewrite R. reflexivity. rewrite R. right; reflexivity.

  (* 3 left, 1-limb copy runs *)
  vm_compute in BC. exists (k+1). repeat split; try (assumption || lia). 
  rewrite (read_unchanged m rp up n) by lia. rewrite copy_one_limb. reflexivity.
  rewrite N.sub_add_distr, R. reflexivity.

  (* 3 left, 1-limb copy skipped: impossible *)
  vm_compute in BC. discriminate. 

  (* case: after 1-limb copy -> exit (postcondition) *)
  destruct PRE as (k & MEM & RSI & RDI & RDX & K & R).
  destruct R as [R|R]; rewrite R in RDX; psimpl in RDX.
  all: repeat x64_step.

  (* 0 left, 2-limb copy runs: impossible *)
  vm_compute in BC. discriminate.

  (* 0 left, 2-limb copy skipped *)
  replace n with k by lia. assumption. 

  (* 2 left, 2-limb copy runs *)
  vm_compute in BC. rewrite (read_unchanged m rp up n) by lia. 
  replace (8+up+8*k) with (up + 8*(k+1)) by lia. 
  rewrite copy_one_limb. replace n with (k+1+1) by lia. 
  replace (8+rp+8*k) with (rp + 8*(k+1)) by lia. rewrite (read_unchanged m rp up n) by lia.
  rewrite copy_one_limb. reflexivity.

  (* 2 left, 2-limb copy skipped: impossible *)
  replace n with (k+1+1) by lia. discriminate.

Qed.
