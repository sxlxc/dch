module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphOverlay
import Mathlib.Tactic

/-! The live row inventory determines both the placement and the graph body. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp
open TieBookWrapper (Heap Row Split emptySep)
open DisjointCoreCreate
open SymbolicCreate (HeapSub)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace GraphRows
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}

open SpineCore
variable {tab : IncidentTable} {j : Fin 10} {v : Loc}

structure Raw (x : Data) (root : ℕ) (tab : IncidentTable) (h : Heap) : Prop where
  nd : (x.liveIds root tab).Nodup
  cover : h.keys = (x.liveIds root tab).toFinset
  header : h.lookup root = some (headerRow x)
  records : ∀ v ∈ x.all, h.lookup (tab v).addr = some (incidentRow (tab v))
  pointer : ∀ v ∈ x.all, ∃ q, h.lookup v.addr = some q ∧ q 6 = .ptr (tab v).addr
  cache : ∀ v ∈ x.all, ∃ q, h.lookup v.cache = some q ∧ rewind x v.cache q = cached v

namespace Raw
variable (a : Raw x root tab h)
include a

theorem unique : (x.ids root).Nodup := (List.nodup_append.mp a.nd).1
theorem unique_body : x.bodyIds.Nodup := (List.nodup_cons.mp a.unique).2
theorem head_free : root ∉ x.bodyIds := (List.nodup_cons.mp a.unique).1
theorem live (m : i ∈ x.ids root) : i ∈ h := by
  rw [←Finmap.mem_keys,a.cover,List.mem_toFinset]
  exact List.mem_append_left _ m

theorem read {q : Row} (lk : h.lookup i = some q) :
    (placed x root tab h).lookup i = some (rewind x i q) := by
  apply mapped_read _ _ lk
  rw [← List.mem_toFinset,←a.cover,Finmap.mem_keys]
  exact Finmap.mem_of_lookup_eq_some lk

theorem unmask (ports : ∀ i q, h.lookup i = some q → ∀ j, port x i j →
    q j = .nil ∨ ∃ t, (t ∈ h.keys ∨ OwnerPort (schedule x) i j) ∧ q j = .ptr t) :
    Mask (placed x root tab h) h (schedule x) := by
  have keys : h.keys = (placed x root tab h).keys := a.cover.trans (mapped_keys ..).symm
  refine ⟨keys,?_⟩
  intro i q lk
  have n := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rw [←keys,Finmap.mem_keys] at n
  obtain ⟨u,l⟩ := Finmap.mem_iff.mp n
  have eq := (Option.some.inj (lk.symm.trans (a.read l)))
  subst q
  refine ⟨_,l,?_⟩
  intro j
  by_cases e : port x i j
  · have vacant : rewind x i u j = .nil := by simp [rewind,e]
    rcases ports _ _ l j e with v|v
    · exact .inl (v.trans vacant.symm)
    exact .inr ⟨e.high,vacant,keys ▸ v,e⟩
  exact .inl (by simp [rewind,e])

theorem off {i : ℕ} (m : i ∈ x.bodyIds)
    (other : ∀ v ∈ x.all, i ≠ v.addr) :
    (placed x root tab h).lookup i = (body x h).lookup i := by
  obtain ⟨q,l⟩ := Finmap.mem_iff.mp (a.live (List.mem_cons_of_mem _ m))
  have neg : i ∉ x.all.map Loc.addr := by
    rintro n
    obtain ⟨v,n',rfl⟩ := List.mem_map.mp n
    exact other _ n' rfl
  rw [a.read l,body,mapped_read _ m l]
  simp [stripped,neg]

omit a in
theorem base_keys : (base x root h).keys = (x.ids root).toFinset := by
  ext i
  change i ∈ ((mapped h x.bodyIds (stripped x)).insert root _).keys ↔
    i ∈ (root :: x.bodyIds).toFinset
  simp only [Finmap.mem_keys,Finmap.mem_insert,List.mem_toFinset,List.mem_cons]
  rw [←Finmap.mem_keys,mapped_keys,List.mem_toFinset]

theorem table_off (m : v ∈ x.all) : (tab v).addr ∉ x.ids root := by
  exact fun n => (List.nodup_append.mp a.nd).2.2 _ n _ (List.mem_map_of_mem (f:=fun v => (tab v).addr) m) rfl

end Raw
end GraphRows
end DCH.Unified.Merger.PhysMergerFinal.Finish
