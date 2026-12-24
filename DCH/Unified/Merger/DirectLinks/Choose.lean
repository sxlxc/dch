module

public import DCH.Unified.Merger.DirectLinks.Capture
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open Splice MergerReplaceCycle.Shared

inductive Choice (h : Rows 10) (root : ℕ) (side : Bool) (xs ys : List Site)
    (a : Site) (base pub : ℕ) (twin : Word) (shared : Prop) : Prop
  | single {c} (x : Slot h root side xs a c) (addr : pub = a.addr)
      (nil : twin = .nil) (absent : ¬ shared) :
      Choice h root side xs ys a base pub twin shared
  | dual {b c e} (x : Slot h root side xs a c) (y : Slot h root (!side) ys b e)
      (pair : Pair c e h base pub) (ptr : twin = .ptr e.victim) (present : shared) :
      Choice h root side xs ys a base pub twin shared

variable {d : Directory} {dir : ℕ} {I : Inputs} {loc : LocatorTable} {side : Bool}
  {h g : Rows 10} {root : ℕ} {xs ys : List Site} {a : Site}

theorem View.choose (v : View d dir I loc side h root xs ys)
    (keep : DirectLinks.Keeps h g root xs ys) (legal : I.Legal) (ma : a ∈ xs)
    (exposed : a.point ∈ I.visible) :
    Choice g root side xs ys a (d.base a.point) (loc.locate a.point)
      (fieldAt h a.addr 4) (a.point ∈ I.side (!side)) := by
  obtain ⟨c,x⟩ := v.incoming ma keep
  obtain ⟨z,mz,ez,addr⟩ := v.published a.point exposed
  have pub : z ∈ ys ∨ loc.locate a.point = a.addr := by
    rcases List.mem_append.mp mz with m|m
    · exact .inr (addr.symm.trans (congrArg Site.addr (unique legal v.left m ma ez)))
    exact .inl m
  rcases (v.x.2 a ma).1 with ⟨nil,absent⟩|⟨b,mb,eq,ptr⟩
  · exact .single x (pub.resolve_left (fun m => absent (List.mem_map.mpr ⟨z,m,ez⟩)))
      nil (by rw [← v.right];exact absent)
  obtain ⟨e,y⟩ := v.flip.incoming (g:=g) mb (fun i m => keep i
    (by simpa only [addresses,List.flatMap_append,List.mem_append,or_comm] using m))
  have which : loc.locate a.point = a.addr ∨ loc.locate a.point = b.addr :=
    pub.symm.imp_right (fun m => addr.symm.trans (congrArg Site.addr
      (unique legal v.right m mb (ez.trans eq.symm))))
  exact .dual x y (v.pair ma mb eq which keep x y) (by rw [y.addr];exact ptr)
    (by rw [← v.right];exact List.mem_map.mpr ⟨b,mb,eq⟩)

def stage : Step regs 10 := .seqList [
  .copy 16 0,.copy 17 1,.copy 18 3,.copy 19 11,.copy 20 13,.clear 8,
  .ifEq 21 8 (.copy 18 10) (.copy 21 10),
  .ifEq 13 8 .skip (.seqList [.read 13 3 30,.read 13 5 31,.read 13 7 32,
    .read 13 3 12,.ifEq 12 8 (.copy 18 12) .skip])]

def spliceCode (side : Bool) : CertRefine.Program :=
  ifEq 13 8 (branch side 10 (Splice.routine side))
    (branch side 10 fun i => branch (!side) 12
      (fun j => .seq 8 (prepare i j) (Splice.routine side i)))

def sourceCode (side : Bool) : Code :=
  .seq 8 (stage.toRoutine 8) ((spliceCode side).bank 64)

def Retired (h g : Rows 10) (root pub : ℕ) (side : Bool) (xs ys : List Site)
    (a : Site) (base : ℕ) (shared : Prop) (c : Cut) (extra : Fin 64 → Word) :=
  (¬ shared ∧ g = h ∧ Slot h root side xs a c ∧ pub = a.addr ∧ c.old 4 = .nil) ∨
  (shared ∧ ∃ b x y, Slot h root side xs a x ∧ Slot h root (!side) ys b y ∧
    Pair x y h base pub ∧ Ready x y c h g pub ∧ c.parent = x.parent ∧
    x.old 4 = .ptr y.victim ∧ extra 14 = y.old 3 ∧ extra 15 = y.old 5 ∧ extra 16 = y.old 7)

theorem branch_runs {port : Fin 16} {s t : Mem} {i k peak : ℕ}
    {next : Fin 10 → CertRefine.Program} (ptr : s.reg port = .ptr i)
    (top : s.reg 3 = .ptr root) (go : (next (slot side root i)).Runs s t k peak) :
    (branch side port next).Runs s t (k+1) peak := by
  unfold slot at go
  by_cases e : i = root
  · rw [ite_eq_left e] at go
    exact (ifEq_true (by rw [ptr,top,e]) go).mono le_rfl (max_le go.input_size le_rfl)
  rw [ite_eq_right e] at go
  exact (ifEq_false (by simp [ptr,top,e]) go).mono le_rfl (max_le go.input_size le_rfl)

end DCH.Unified.Merger.DirectLinks
