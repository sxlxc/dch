module

public import DCH.Hull.ChartLineIntern
import Mathlib.Tactic

/-! Line registration extends the coordinate table and preserves all resident pages and ownership tests. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Lines
open PointerMachine HeapFrame IntervalTree Parametric Incidence
open IntervalTree.Registry.Native (Lane loc moreExtra fresh fresh_free register addKey)
open BucketMemory.Native (storage loc_mem)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {c b : Config} {h k m frame : Rows 6} {i r a : ℕ} {db : Links}
  {p : Point} {v : Record} {s t : Mem} {d : Book}


open Outer.Catalog (TicketBook)
open BucketMemory.Native (Joint Aligned Labels)
open BucketMemory (Valid Distinct)
variable {B : TicketBook} {f : Fleet} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {idx : BucketMemory.State V} {j : ℕ}

theorem Change.pages (add : Change c b h k db a i p) : b.pages=c.pages ∧ b.page=c.page := by
  rcases add.result with ⟨rfl,_⟩|⟨_,rfl,_⟩ <;> exact ⟨rfl,rfl⟩

theorem Change.active (add : Change c b h k db a i p) (u : ℕ) :
    b.active u ↔ c.active u := by
  simp [Config.active,add.live]

theorem Change.align (add : Change c b h k db a i p) (old : Aligned c.registry c.page f idx) :
    Aligned b.registry b.page f idx := by
  rw [add.pages.2]
  exact ⟨fun u hu v hv => old.injective ((add.active u).mp hu) ((add.active v).mp hv),
    fun u hu => old.slots u ((add.active u).mp hu)⟩

theorem Stored.agree (rep : Stored c h db B) (name : c.point=B.decode)
    (hit : c.line j) (p : Point) : (B.intern p).ret.decode j=c.point j := by
  rw [name]
  exact (B.intern_ok p).1.decode _ (rep.bound _ hit)

theorem Stored.extend (rep : Stored c h idx.links B) (name : c.point=B.decode)
    (ok : Valid hp c.point idx) (apart : Distinct c.point idx) (p : Point) :
    Valid hp (B.intern p).ret.decode idx ∧ Distinct (B.intern p).ret.decode idx := by
  have same (i) (hi : idx.links.actual.owner i≠none) :
      (B.intern p).ret.decode i=c.point i :=
    rep.agree name (by
      by_contra miss
      exact hi (Registry.Native.unused_owner (k:=.actual) rep.registry miss)) p
  refine ⟨⟨ok.1,ok.2.1,?_⟩,?_⟩
  · intro q u
    rw [ok.2.2]
    apply exists_congr
    intro i
    exact and_congr_right fun own => by rw [same i (by simp [own])]
  · intro i j hi hj eq
    rw [same _ hi,same _ hj] at eq
    exact apart _ _ hi hj eq

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
