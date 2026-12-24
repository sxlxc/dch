module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordBracket
public import DCH.Unified.Merger.SpineFront.GuardPins
import Mathlib.Tactic

/-! The physical insertion creates the geometrically specified cut, with
a complete mark run, two independent point copies and two live pins. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

open MarkerGap
variable {pre tail : List Loc} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
  {m : MarkerGap S T H}

theorem Output.fresh (a : Output h g root d l r vs top c) : c.addr ∉ h := by
  obtain ⟨_,p,b⟩ := a.split
  intro live
  refine p.sep c.addr ?_ (Finmap.mem_of_lookup_eq_some b.header)
  rwa [←Finmap.mem_keys,placed_keys,Finmap.mem_keys]

theorem Output.pinned (a : Output h g root d l r vs top c) : SpineFront.PinnedRow g c l r := by
  obtain ⟨_,p,b⟩ := a.split
  rw [p.eq]
  refine ⟨⟨?_,?_⟩,_,TieBookWrapper.rightRead p.sep b.header,rfl,rfl,rfl,rfl⟩
  · rw [show c.left.point = l.point from (congrArg Loc.point b.left).trans rfl]
    exact TieBookWrapper.rightRead p.sep b.defnL
  rw [show c.right.point = r.point from (congrArg Loc.point b.right).trans rfl]
  exact TieBookWrapper.rightRead p.sep b.defnR

structure Realized (c : Cut) (τ : Params) (m : MarkerGap S T H) (k : Shortcut) : Prop where
  eval : c.symbolic.evalOption τ = some k
  guard : m.guardedCut H = some k
  effective : k.effective T
  legal : k.Local (upperClosure S) (upperClosure T)
  strict : StrictLocal k S T
  small : k.extent (upperClosure T) ⊆ m.slab
  away : ∀ u ∈ H, Disjoint (k.extent (upperClosure T)) (u.extent (upperClosure T))
  separated : (↑(insert k H) : Set Shortcut).PairwiseDisjoint (fun u => u.extent (upperClosure T))
  spacing : passes m (insert k H)

def Plan (l r : Loc) (vs : List Loc) (τ : Params) (m : MarkerGap S T H) : Prop :=
  Exterior m ∧ m.eligible H = l.eval τ :: vs.map (Loc.eval τ) ++ [r.eval τ] ∧
    (↑H : Set Shortcut).PairwiseDisjoint (fun u => u.extent (upperClosure T))

theorem Output.realized (x : Output h g root d l r vs top c) (nonempty : vs ≠ [])
    (a : Plan l r vs τ m) : ∃ k, Realized c τ m k := by
  obtain ⟨k,run,left,right,eff,strict⟩ := chord_of_run a.1 a.2.1 nonempty
  obtain ⟨_,_,legal,_,small,away⟩ := legal_chord a.1 run
  obtain ⟨_,_,b⟩ := x.split
  refine ⟨k,SymShortcut.evalOption_eq_some ?_ ?_,run,eff,legal,strict,small,away,
    separate a.1 run a.2.2,?_⟩
  · change k.left = c.left.point.eval τ
    rw [show c.left.point = l.point from (congrArg Loc.point b.left).trans rfl]
    exact left
  · change k.right = c.right.point.eval τ
    rw [show c.right.point = r.point from (congrArg Loc.point b.right).trans rfl]
    exact right
  simpa [run] using four a.1 a.2.2

theorem birth (a : Window s.heap root d l r vs top)
    (ord : ordered (span pre l vs r tail))
    (live : ∀ v ∈ span pre l vs r tail, ∀ i, v.shortcut = some i → i ∈ s.heap)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t c, (install d).Runs s t (5*vs.length+58) (s.size+3) ∧
      Output s.heap t.heap root d l r vs top c ∧ t.reg 9 = .ptr c.addr ∧
      t.reg 0 = .ptr r.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root ∧
      Bracket (span pre l (vs.map (recolor c.addr)) r tail) c l r ∧
      SpineFront.PinnedRow t.heap c l r ∧
      ∀ {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {m : MarkerGap S T H},
        Plan l r vs τ m → ∃ k, Realized c τ m k := by
  obtain ⟨_,_,run,out,head,left,right,hdr⟩ := install_runs a lo hi tag
  obtain ⟨_,_,b⟩ := out.split
  exact ⟨_,_,run,out,head,left,right,hdr,b.bracket ord
    (fun v mv eq => out.fresh (live v mv _ eq)) a.inside,out.pinned,
    fun p => out.realized a.inside p⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
