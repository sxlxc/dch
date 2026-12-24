module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecDispatch
import Mathlib.Tactic

/-! The two edit branches sharing a register bank suffice for a compressed
merger. This includes creation, public names, frame access and reclamation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open TieBookWrapper (volume values Returned)
open DCH.JoinDelete.Physical (Directory)
variable {P : Invariant} {D E : Directory} {k : ℕ}
open DisjointCoreFront (PerturbedEdit Supplied supplied_replace)
open SpineBack (Output flipUnits)
variable {R A : ℕ}

def cost (P : Invariant) (A : ℕ) := max (rate P) ((A+5)*2)

theorem allowance (P : Invariant) (A : ℕ) : C_spine ≤ cost P A :=
  (Nat.le_add_right ..).trans ((le_max_right ..).trans (le_max_left ..))

theorem fee (P : Invariant) (A : ℕ) : A+5 ≤ cost P A :=
  (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans (le_max_right ..)

open StaticCore (lift lift_runs)

def core {width : R_core ≤ R} {code : Bool → Bool → Bool → Routine R 10}
    (edits : ∀ depth, EditRuns P depth width A (code depth)) : TieBookWrapper.DisjointPaddedMerger where
  regs := R
  hregs := hregs.trans width
  C := cost P A
  hC := hC_spine.trans_le (allowance P A)
  createCore := lift width create
  flipCore side := dispatch width (fun depth => code depth true side)
  replaceCore side := dispatch width (fun depth => code depth false side)
  reclaimCore := lift width reclaim
  CoreRep := Stored P
  root_mem := Stored.root_mem
  live_space a := a.space.trans (Nat.mul_le_mul_right _ (allowance P A))
  base_disjoint := Stored.base
  locator_base := Stored.locator_base
  inj_loc := Stored.inj_loc
  closed_ptrs := Stored.closed_ptrs
  rep_congr_dir := Stored.change
  createCore_runs := by
    intro d I s f a b legal heap ds left right na nb
    let e := Fin.castLEEmb width
    let v := RegisterMap.gather e s
    obtain ⟨t,r,u,k,h,w,run,root,rep,out,paid⟩ :=
      create_run P d I v f a b legal heap ds left right na nb
    have cap := Nat.mul_le_mul_right (volume I) (show rate P ≤ cost P A from le_max_left ..)
    let z := RegisterMap.store e s.reg t
    have reg (i : Fin R_core) : z.reg (e i) = t.reg i := RegisterMap.inside ..
    refine ⟨z,r,u,k,h,w,(lift_runs width run).mono le_rfl (Nat.add_le_add_right cap _),?_,
      rep,?_,paid.trans cap⟩
    · exact (reg ⟨9,by have := hregs;omega⟩).trans root
    change Returned _ t.heap h f (z.reg (e ⟨0,by have := hregs;omega⟩)) _
    rw [reg];exact out
  flipCore_runs := by
    intro D root I K u k h side p s f rep legal flags vis left right win heap sep dir top ptr
    have domain : I.points ∪ [p].toFinset = I.points :=
      Finset.union_eq_left.mpr (by simpa using Tie.visible_point vis)
    have stored : DirStored10 D f (I.points ∪ [p].toFinset) := domain.symm ▸ dir
    obtain ⟨t,v,j,g,w,run,root',rep',out,keep,paid⟩ :=
      dispatch_runs edits (s:=s) rep (.flip legal flags vis left right win) ⟨heap,sep⟩ ptr top stored
        (fun bad => Bool.noConfusion bad)
    simp only [Output,ite_true] at out
    have units : 1 + [p].length + (I.report I).length = 2 := flipUnits I p
    rw [units] at paid
    have cap : A * (volume I + [p].length) ≤ cost P A * volume I := by
      apply le_trans _ (Nat.mul_le_mul_right _ (le_max_right ..))
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.le_add_right ..) (by simp only [volume,List.length_singleton];omega)
    exact ⟨t,v,j,g,w,run.mono le_rfl (Nat.add_le_add_right cap _),out.1,out.2.1,root',out.2.2,
      rep',keep,paid.trans (Nat.add_le_add_left (le_max_right ..) _)⟩
  replaceCore_runs := by
    intro D root I H u k h side p xs s f a K rep legal flags edit gone _ heap sep dir top ptr pkt _
    obtain ⟨t,v,j,g,w,run,root',rep',out,keep,paid⟩ :=
      dispatch_runs edits (s:=s) rep (.replace legal flags edit gone) ⟨heap,sep⟩ ptr top dir
        (supplied_replace dir pkt)
    have bound : A ≤ cost P A := (Nat.le_add_right ..).trans (fee P A)
    exact ⟨t,v,j,g,w,run.mono le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _),
      root',rep',out,keep,paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (fee P A)) _)⟩
  reclaimCore_runs := by
    intro D root I H u k h s f rep heap sep top
    obtain ⟨t,w,run,out,paid⟩ := reclaim_run (RegisterMap.gather (Fin.castLEEmb width) s) f
      rep heap sep top
    exact ⟨_,w,lift_runs width run,out,paid.trans (Nat.mul_le_mul_right _ (le_max_left ..))⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
