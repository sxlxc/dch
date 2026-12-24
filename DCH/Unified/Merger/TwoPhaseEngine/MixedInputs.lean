module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedSelect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay Fusion Refine Refine.Stationary
open TieBookWrapper (Heap Split)
open GuardWindowBridge Schedule
open scoped Classical

inductive Item (S T : Finset Point) (H : Finset Shortcut)
  | previous (z : SiteData)
  | stationary (j : Job S T H) (m : ℕ)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {d : Bool}
  {s t : State} {x : Data} {h base : Heap} {items : List (Item S T H)}
  {prior : List Event} {z : SiteData}

def Item.site : Item S T H → SiteData
  | .previous z => z
  | .stationary j _ => j.z

def Item.extra : Item S T H → ℕ
  | .previous .. => 0
  | .stationary j m => peak ∅ m + 9 * probes [j] + 9

def sites (items : List (Item S T H)) := items.map Item.site

def Item.ready (x : Data) (d : Bool) (τ : Params) (h : Heap) (s : State) :
    Item S T H → Prop
  | .previous z => z.polarity = d ∧ z.leftUsed = false ∧ z.rightUsed = false
  | .stationary j m => j.z.polarity = !d ∧ j.z.leftUsed = false ∧ j.z.rightUsed = false ∧
      Space m [j] [] ∧ PreparedJobs x (!d) τ [j] ∧
      ProbeReady x (!d) τ h (checked d s j.z) j ∧ Straddles x (!d) τ s.heap j

structure Input (x : Data) (d : Bool) (τ : Params) (h base : Heap) (s : State)
    (items : List (Item S T H)) (prior : List Event) : Prop where
  region : Region s.heap base ((sites items).flatMap SiteData.ids)
  work : Worklist s.heap (sites items)
  head : s.reg (port 0) = front ((sites items).map SiteData.addr)
  zero : saved s (arg 9) = .nil
  log : Contact.Log base prior
  events : saved s (Emit.source 3) = headE prior
  inc : Seed.Contains h base
  ready : ∀ item ∈ items, Item.ready x d τ h s item

theorem ready_move (ok : ∀ item ∈ items, Item.ready x d τ h s item)
    (same : ∀ i ∈ (sites items).flatMap SiteData.ids, t.heap.lookup i = s.heap.lookup i) :
    ∀ item ∈ items, Item.ready x d τ h t item := by
  intro item mem
  specialize ok _ mem
  cases item with
  | previous => exact ok
  | stationary j m =>
    obtain ⟨pol,left,right,size,prep,live,cur⟩ := ok
    have eq (i) (n : i ∈ j.z.ids) := same i (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem mem,n⟩)
    refine ⟨pol,left,right,size,prep,live.move eq ?_,?_⟩
    · simp (disch := first | apply slots_ne;decide | exact apart _ _)
        [checked,current,putFlags,reg_saved,Store.put]
    simpa only [Straddles,field,eq _ (by simp [site_parts] : j.z.addr ∈ j.z.ids)] using cur

theorem Item.space {j : Job S T H} {m : ℕ} {tail : List SiteData}
    (reg : Region s.heap base (j.z.ids ++ tail.flatMap SiteData.ids)) :
    peak base m + (tail.flatMap SiteData.ids).length + 9 * probes [j] + 9 ≤
      s.size + (Item.stationary j m).extra := by
  have len := reg.cardinality
  rw [List.length_append] at len
  simp only [Store.size,Item.extra,peak,Finmap.keys_empty,Finset.card_empty]
  omega

end DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
