module

public import DCH.Hull.ChartBucketEdit
public import DCH.Parametric.BucketRepair
import Mathlib.Tactic

/-! Space during bucket repair. A line can change its owner, so the
population of a single resident may increase. Over all registered pages
the occupied slots are counted by the disjoint union of owner lists. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree Parametric
open IntervalTree.BucketMemory (contents Valid Distinct)
open IntervalTree.BucketMemory.Native (capacity)
open IntervalTree.Incidence (Ref)
open Registry (occupants occupants_ok)
open scoped Classical

def Config.heads (c : Config) : Finset ℕ :=
  c.registry.nodes.live.biUnion (fun r => match r with
    | .head u => {u}
    | .line _ => ∅)

@[simp] theorem Config.mem_heads {c : Config} {u : ℕ} : u∈c.heads ↔ c.active u := by
  constructor
  · intro hu
    obtain ⟨r,hr,hit⟩ := Finset.mem_biUnion.mp hu
    cases r with
    | line i => exact (Finset.notMem_empty u hit).elim
    | head j => cases Finset.mem_singleton.mp hit; exact hr
  · intro hu
    exact Finset.mem_biUnion.mpr ⟨.head u,hu,Finset.mem_singleton_self _⟩

variable {c : Config} {h k : Rows 6} {m b : Fleet} {epoch next : Epoch}

theorem count_eq {point : ℕ→Point} {db : DB} (valid : Valid baseHeap.toVerticalHeap point db)
    (unique : Distinct point db) (u : ℕ) :
    (contents db u).card=db.links.actual.count u := by
  obtain ⟨_,rep⟩ := valid.1.1
  have spec := occupants_ok rep u
  have fields : contents db u=(occupants db.links.actual u).image point := by
    ext p
    simp only [Finset.mem_image,spec.2,valid.2.2]
  rw [fields,Finset.card_image_of_injOn, spec.1]
  intro i hi j hj eq
  exact unique i j (by rw [(spec.2 i).mp hi];simp) (by rw [(spec.2 j).mp hj];simp) eq

def held (c : Config) (epoch : Epoch) :=
  c.heads.biUnion (occupants epoch.db.links.actual)

theorem At.held_iff (st : At c h m epoch) (i : ℕ) :
    i∈held c epoch ↔ epoch.db.links.actual.owner i≠none := by
  obtain ⟨_,rep⟩ := st.valid.1.1
  simp only [held,Finset.mem_biUnion,Config.mem_heads,fun u => (occupants_ok rep u).2]
  constructor
  · rintro ⟨u,_,hu⟩
    simp [hu]
  · intro en
    cases eq : epoch.db.links.actual.owner i with
    | none => exact (en eq).elim
    | some u => exact ⟨u,st.joint.registry.room .actual i u eq,rfl⟩

theorem At.held_count (st : At c h m epoch) :
    (held c epoch).card=∑u∈c.heads,(contents epoch.db u).card := by
  obtain ⟨_,rep⟩ := st.valid.1.1
  unfold held
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun u _ =>
      (occupants_ok rep u).1.trans (count_eq st.valid st.distinct u).symm
  · intro i _ j _ diff
    exact Finset.disjoint_left.mpr fun a ha hb => diff
      (Option.some.inj (((occupants_ok rep i).2 a).mp ha |>.symm.trans (((occupants_ok rep j).2 a).mp hb)))

def slotSize (m : Fleet) (j : ℕ) := 2+7*(m j).image.points.card

theorem At.capacity_eq (st : At c h m epoch) :
    capacity c.pages m=(∑r∈c.pages \ (c.heads.image c.page),slotSize m r)+
      (∑_∈c.heads,2)+7*(held c epoch).card := by
  have sub : c.heads.image c.page ⊆ c.pages := by
    intro r hr
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    exact st.joint.allocated u (Config.mem_heads.mp hu)
  have inj : Set.InjOn c.page (↑c.heads : Set ℕ) :=
    fun _ hi _ hj => st.aligned.injective (Config.mem_heads.mp hi) (Config.mem_heads.mp hj)
  have eq (u) (hu : u∈c.heads) : slotSize m (c.page u)=2+7*(contents epoch.db u).card := by
    rw [slotSize,st.points (Config.mem_heads.mp hu)]
  change (∑r∈c.pages,slotSize m r)=_
  rw [← Finset.sum_sdiff sub,Finset.sum_image inj,Finset.sum_congr (s₁:=c.heads) rfl eq,
    Finset.sum_add_distrib,← Finset.mul_sum,st.held_count,Nat.add_assoc]

theorem At.space_nonincreasing (st : At c h m epoch) (done : At c k b next)
    (step : c.step h k m b next.db)
    (sub : ∀i,next.db.links.actual.owner i≠none → epoch.db.links.actual.owner i≠none) :
    c.space k b≤c.space h m := by
  have shrink : (held c next).card≤(held c epoch).card :=
    Finset.card_le_card fun i hi => (st.held_iff i).mpr (sub i ((done.held_iff i).mp hi))
  have same (r) (hr : r∈c.pages \ c.heads.image c.page) : slotSize b r=slotSize m r := by
    have no : ∀u,c.active u → r≠c.page u := by
      intro u hu eq
      exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_image.mpr ⟨u,Config.mem_heads.mpr hu,eq.symm⟩)
    simp only [slotSize,step.dormant r no]
  rw [Config.space,Config.space,step.overhead_eq,done.capacity_eq,st.capacity_eq,Finset.sum_congr rfl same]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left 7 shrink) _) _

end DCH.Primal.Physical.ChartIndex.Buckets
