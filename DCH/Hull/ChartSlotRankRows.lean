module

public import DCH.Hull.ChartSlotRankShield
import Mathlib.Tactic

/-! Split off the rank rows and lift a rank step over the same nine-field heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

variable {v b : Tagged hs hp j} {e : Slot.Table (epochHeight j)}
  {r : Route (epochHeight j)} {z k : Rows 6} {K J : Rows 9}
  {g : Names} {F : ℕ}

def trim (Y : Rows F) (u : Finset ℕ) : Rows F :=
  Finmap.keysLookupEquiv.symm ⟨⟨Y.keys ∩ u,fun i => if i∈u then Y.lookup i else none⟩,
    fun i => by by_cases hit : i∈u <;> simp [hit,Finmap.lookup_isSome,Finmap.mem_keys]⟩

@[simp] theorem trim_keys (Y : Rows F) (u : Finset ℕ) :
    (trim Y u).keys=Y.keys ∩ u := by simp [trim]
@[simp] theorem trim_lookup (Y : Rows F) (u : Finset ℕ) (i : ℕ) :
    (trim Y u).lookup i=if i∈u then Y.lookup i else none := by simp [trim]

def spare (Y : Rows F) (m : Rows 6) : Rows F := trim Y (Y.keys \ m.keys)

theorem spare_lookup (Y : Rows F) (m : Rows 6) {i : ℕ} (off : i∉m) :
    (spare Y m).lookup i=Y.lookup i := by
  by_cases hit : i∈Y
  · simp [spare,Finmap.mem_keys,hit,off]
  · simp [spare,Finmap.mem_keys,hit,Finmap.lookup_eq_none.mpr hit]

theorem split_rank (old : Over m H) :
    project H=m ∪ spare (project H) m ∧ m.Disjoint (spare (project H) m) := by
  constructor
  · apply Finmap.ext_lookup;intro i
    by_cases live : i∈m
    · rw [Finmap.lookup_union_left live];exact old i live
    · rw [Finmap.lookup_union_right live,spare_lookup _ _ live]
  · intro i hi hit
    have mem : i∈(spare (project H) m).keys := hit
    simp [spare,Finmap.mem_keys,hi] at mem

structure FrameChange (m k : Rows 6) (H K : Rows 9) : Prop where
  tracks : Over k K
  away : ∀i,i∈H → i∉m → i∉k ∧ K.lookup i=H.lookup i

theorem frame_change (eq : project H=m ∪ frame) (dis : k.Disjoint frame) :
    FrameChange m k H (RecordFields.heap (extra H) (k ∪ frame)) := by
  constructor
  · intro i hi
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
    rw [project_lookup,RecordFields.lookup,Finmap.lookup_union_left hi,rd]
    simp only [Option.map_some,Option.some.injEq]
    funext j;exact RecordFields.first ..
  · intro i live off
    have mem : i∈(project H).keys := by rw [project_keys];exact live
    rw [eq,Finmap.keys_union] at mem
    have miss : i∉k := fun hi => dis i hi ((Finset.mem_union.mp mem).resolve_left off)
    refine ⟨miss,?_⟩
    have original := congrArg (Finmap.lookup i) (recover H)
    rw [RecordFields.lookup,eq,Finmap.lookup_union_right off] at original
    rw [RecordFields.lookup,Finmap.lookup_union_right miss];exact original

theorem schedule_runs (v : Tagged hs hp j) (p : Point) (big room fresh_) (s : Raw 24)
    (state : Blocks.State v db ids (slotBank s m) m) (old : Over m s.heap) :
    let b := (v.add p big room fresh_).ret
    ∃t k e js r,schedule.Runs s t (215*(j+1)+7) (s.size+2) ∧
      FrameChange m k s.heap t.heap ∧ Shield s.heap t.heap ∧ Committed v b db e js m k r s.reg t.reg := by
  let u : Transaction := ⟨s.reg,project s.heap⟩
  obtain ⟨eq,dis⟩ := split_rank old
  obtain ⟨t,k,e,js,r,run,heap,away,idle,post⟩ :=
    issue_runs v p big room fresh_ u eq dis (state_heap state rfl)
  have lift_ := growing_issue.runs (extra s.heap) (support s.heap) run
  have back : RecordFields.store (extra s.heap) u=s := by
    simp only [RecordFields.store,u,recover]
  have size : u.size=s.size := by simp [u,Store.size]
  rw [back,size] at lift_
  refine ⟨_,k,e,js,r,lift_,?_,?_,post⟩
  change FrameChange m k _ (RecordFields.heap (extra s.heap) t.heap)
  rw [heap];exact frame_change eq away
  change Shield _ (RecordFields.heap (extra s.heap) t.heap)
  rw [heap];exact shield state old eq away idle

def imageRanks (g : Names) (k : Rows 6) (K : Rows 9) : Rows 6 :=
  trim (project K) (k.keys.image g)

theorem image_ranks (old : Over k J) (emb : Embeds g ∅ J K) :
    Embeds g ∅ k (imageRanks g k K) ∧ Over (imageRanks g k K) K := by
  refine ⟨⟨?_,by simp,?_,by simp⟩,?_⟩
  · rw [imageRanks,trim_keys,project_keys]
    simp only [Finmap.keys_empty,Finset.empty_union]
    apply Finset.inter_eq_right.mpr
    intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (show a∈k from ha)
    obtain ⟨_,found,_⟩ := old.lookup rd
    exact emb.member (Finmap.mem_of_lookup_eq_some found)
  · intro i row rd
    obtain ⟨v,found,rfl⟩ := old.lookup rd
    rw [imageRanks,trim_lookup,ite_eq_left (Finset.mem_image_of_mem _
      (show i∈k.keys from Finmap.mem_of_lookup_eq_some rd)),project_lookup,emb.localRow _ _ found]
    rfl
  · intro i live
    have mem : i∈(imageRanks g k K).keys := live
    rw [imageRanks,trim_keys] at mem
    rw [imageRanks,trim_lookup,ite_eq_left (Finset.mem_inter.mp mem).2]

theorem FrameChange.transferred (old : FrameChange m k H J) (emb : Embeds g ∅ J K)
    (closed : Closed H) (held : ∀i∈H.keys,g i=i) :
    FrameChange m (imageRanks g k K) H K := by
  refine ⟨(image_ranks old.tracks emb).2,?_⟩
  intro i live off
  obtain ⟨miss,eq⟩ := old.away i live off
  constructor
  · intro bad
    have hit : i∈(imageRanks g k K).keys := bad
    rw [imageRanks,trim_keys] at hit
    obtain ⟨a,ha,f⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hit).2
    exact miss ((g.injective (f.trans (held i live).symm)) ▸ ha)
  · obtain ⟨row,rd⟩ := Finmap.mem_iff.mp live
    have out := emb.localRow _ _ (eq.trans rd)
    rw [held i live] at out
    rw [out,rd];congr 1
    funext f;exact live_fixed (closed i row rd f) held

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
