module
public import DCH.Unified.Merger.DisjointCoreCreate.HullGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

def scanRate := (Merge.rate+2) + (Sweep.rate+2)*2 + 7
def scanCode := seq Merge.program (seq Sweep.program BackLinks.program)

structure Hull (I : Inputs) (xs ys out : List Loc) : Prop where
  subset : out ⊆ xs ++ ys
  simple : (ids out).Nodup
  symbolic : out.map Loc.point = hull I
  visible : ∀ᶠ t in levels, out.map (Loc.eval t) = (painted t I ∅).visible

variable {s : Mem} {I : Inputs} {xs ys : List Loc}

theorem scanCode_runs (legal : I.Legal) (l : xs.map Loc.point = west I)
    (r : ys.map Loc.point = east I) (a : Stream s.heap xs) (b : Stream s.heap ys)
    (nd : (ids (xs++ys)).Nodup) (left : s.reg 0 = first xs) (right : s.reg 1 = first ys) :
    ∃ t out, Run scanCode s t (scanRate*(xs.length+ys.length)+18) s.size ∧
      t.heap = doubly s.heap out ∧ t.reg 1 = first out ∧ Hull I xs ys out := by
  obtain ⟨u,one,atU⟩ := Merge.program_runs a b nd left right
  obtain ⟨v,out,two,atV,ok,points,sub⟩ :=
    Sweep.program_runs atU (valid legal l r a b nd)
  obtain ⟨t,three,heap,cur⟩ := BackLinks.program_runs atV ok
  have perm : (Merge.mix xs ys).Perm (xs++ys) := List.merge_perm_append _
  have inc : out ⊆ xs ++ ys := fun _ m => perm.mem_iff.mp (sub m)
  have size : out.length ≤ xs.length + ys.length := by
    have setSub : out.toFinset ⊆ (xs++ys).toFinset := fun _ m => List.mem_toFinset.mpr (inc (List.mem_toFinset.mp m))
    have le := (Finset.card_le_card setSub).trans (List.toFinset_card_le _)
    rwa [List.toFinset_card_of_nodup ok.parts.2.1.of_map,List.length_append] at le
  have sz := one (fun _ => .nil)
  obtain ⟨_,go⟩ := sz
  have us : u.size ≤ s.size := go.output_size
  have vs := atV.size
  rw [ordered l r] at points
  refine ⟨t,out,(one.then (two.then three)).mono ?_ (max_le le_rfl (max_le us vs.le)),
    heap,cur,inc,ok.parts.2.1,points,?_⟩
  · rw [perm.length_eq,List.length_append,scanRate]
    conv => rhs; rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
    omega
  filter_upwards [seed_geometry I legal] with t g
  exact (List.map_map ..).symm.trans ((congrArg (List.map (TaggedPoint.eval t)) points).trans
    g.2.2.1)

theorem bankFits : K ≤ spare := by
  have le := (MergerReplace.allowance (predicateBank + PointerBridgeSearch.PtrRegs +
    SymbolicApply.ApplyRegs + SymbolicCreate.CreateRegs + CertRefine.Color.R)).property
  unfold spare
  apply le_trans _ le
  unfold K predicateBank SymbolicCreate.CreateRegs SymbolicCreate.GuardRegs
  omega

def scanMap : Fin (16+K) ↪ Fin R_core :=
  (Fin.natAddEmb 19).trans (Fin.castLEEmb (by unfold R_core;have := bankFits;omega))

def setup : Step 35 10 := .seq (.copy 17 19) (.copy 0 20)
def buildHullRoutine : Routine R_core 10 := .seq (Fin.castAdd spare (8 : Fin 35))
  ((setup.toRoutine 8).bank spare) (RegisterMap.program scanCode scanMap)

theorem buildHull_runs {s : Store R_core 10} (legal : I.Legal)
    (l : xs.map Loc.point = west I) (r : ys.map Loc.point = east I)
    (a : Stream s.heap xs) (b : Stream s.heap ys) (nd : (ids (xs++ys)).Nodup)
    (left : (wide s).reg 17 = first xs) (right : (wide s).reg 0 = first ys) :
    ∃ t out, buildHullRoutine.Runs s t (scanRate*(xs.length+ys.length)+22) s.size ∧
      t.heap = doubly s.heap out ∧ (wide t).reg 20 = first out ∧
      (∀ i : Fin 35, i.val < 19 → (wide t).reg i = (wide s).reg i) ∧ Hull I xs ys out := by
  let v := ((wide s).put 19 ((wide s).reg 17)).put 20 ((wide s).reg 0)
  have init : (setup.toRoutine 8).Runs (wide s) v 3 s.size := (Step.sound _ _ rfl).1
  let z : Store R_core 10 := v.extend (s.extra (R:=35) (K:=spare))
  have move := (setup.toRoutine 8).bank_runs (s.extra (R:=35) (K:=spare)) init
  rw [show (wide s).extend (s.extra (R:=35) (K:=spare)) = s from Store.extend_base s] at move
  let m := RegisterMap.gather scanMap z
  have low (i : Fin 35) : (wide z).reg i = v.reg i := by simp [z,wide]
  have x : (m.base (R:=16) (K:=K)).reg 0 = first xs :=
    (low 19).trans (by simp +decide [v,Store.put,left])
  have y : (m.base (R:=16) (K:=K)).reg 1 = first ys :=
    (low 20).trans (by simp [v,Store.put,right])
  obtain ⟨u,out,call,hp,ptr,hull_⟩ := scanCode_runs legal l r a b nd x y
  obtain ⟨f,go⟩ := call (m.extra (R:=16) (K:=K))
  rw [Store.extend_base] at go
  have run := RegisterMap.runs _ scanMap z.reg go
  rw [show m = RegisterMap.gather scanMap z from rfl,RegisterMap.store_gather] at run
  have head := (RegisterMap.inside scanMap z.reg (u.extend f).reg (MergerInit.Machine.low 1)).trans
    ((read_low ..).trans ptr)
  refine ⟨_,_,(Routine.seq_runs _ move run).mono (by omega) (max_le le_rfl le_rfl),hp,head,?_,hull_⟩
  intro i hi
  have away : ∀ j, scanMap j ≠ Fin.castAdd spare i := by
    intro j eq
    have v' := congrArg Fin.val eq
    change 19 + j.val = i.val at v'
    omega
  have e : i ≠ 19 := by intro he;subst i;exact (lt_irrefl 19) hi
  have e' : i ≠ 20 := by intro he;subst i;exact (by decide : ¬20 < 19) hi
  exact (RegisterMap.outside scanMap z.reg _ away).trans ((low i).trans
    (by simp [v,Store.put,e,e']))

end DCH.Unified.Merger.DisjointCoreCreate
