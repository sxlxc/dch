module
public import DCH.Unified.Merger.SpineCore.Install
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

structure EntryAt (g : Heap) (ps : List Patch) (z : SiteData) (w : Word) : Prop where
  row : ∃ prev, g.lookup z.addr = some (siteRow z prev w)
  high : g.lookup z.hi.addr = some (boundRow z.hi)
  patch : z.owner = none → ⟨z.addr,7,8⟩ ∈ ps

def Feed (g : Heap) (ps : List Patch) : List SiteData → Prop
  | [] => True
  | z::zs => EntryAt g ps z (ptr zs) ∧ Feed g ps zs

variable {g base h f : Heap} {ps : List Patch} {z : SiteData} {w : Word}
  {x : Data} {root : ℕ} {tab : IncidentTable} {xs ys : List SiteData}

theorem EntryAt.allow (a : EntryAt g ps z w) (free : z.owner = none) :
    Site g ps (some z.addr) := by
  obtain ⟨_,lk⟩ := a.row
  rintro _ eq
  obtain rfl := Option.some.inj eq
  exact ⟨⟨by decide,⟨_,lk,rfl⟩,_,a.patch free,rfl,.inl rfl⟩,
    ⟨by decide,⟨_,lk,rfl⟩,_,a.patch free,rfl,.inr rfl⟩⟩

theorem EntryAt.read (a : EntryAt g ps z w) (mask : Mask g h ps) {k : Heap}
    (sp : Split k h f) :
    (∃ r, k.lookup z.addr = some r ∧ r 1 = w ∧ r 3 = .ptr z.hi.addr ∧
      r 5 = optPtr (z.owner.map OwnerRec.addr)) ∧
    ∃ q, k.lookup z.hi.addr = some q ∧ q 0 = .scalar z.hi.kind.code := by
  obtain ⟨_,lk⟩ := a.row
  obtain ⟨_,rd,e⟩ := mask.read lk
  obtain ⟨_,hi,u⟩ := mask.read a.high
  exact ⟨⟨_,sp.read rd,e 1 (by decide),e 3 (by decide),e 5 (by decide)⟩,
    _,sp.read hi,u 0 (by decide)⟩

theorem Feed.turn (l : Feed g ps xs) (r : Feed g ps ys) (z : SiteData) :
    Feed g ps (Init.turn z xs ys).1 ∧ Feed g ps (Init.turn z xs ys).2 := by
  unfold Init.turn
  split
  · exact ⟨r,l⟩
  exact ⟨l,r⟩

private theorem by_index (qs : List SiteData)
    (a : ∀ i (hi : i < qs.length), EntryAt g ps qs[i] (next (qs.map SiteData.addr) i)) :
    Feed g ps qs := by
  induction qs with
  | nil => constructor
  | cons z zs ih =>
    refine ⟨?_,ih fun i hi => a (i+1) (by simpa)⟩
    have v : EntryAt g ps z (next ((z::zs).map SiteData.addr) 0) := a 0 (by simp)
    simpa [next,ptr,front,List.head?_eq_getElem?] using v

theorem feed (live : LiveGraph x root base g tab) (b : Bool) :
    Feed g (schedule x) (x.archive b) := by
  apply by_index
  intro i hi
  let v := (x.archive b)[i]
  have m : v ∈ x.archive b := List.getElem_mem hi
  have n : v ∈ x.both := by cases b <;> simp [Data.both,m]
  have keep {i : ℕ} {r : Row} (mem : i ∈ v.ids) (lk : base.lookup i = some r) :=
    Placement.internal live.graph live.placed (.inr (List.mem_flatMap.mpr ⟨v,n,mem⟩)) lk
  obtain ⟨lk,_,high,_⟩ := (live.graph.resident b).rows i hi
  refine ⟨⟨_,keep List.mem_cons_self lk⟩,keep (by simp [v,SiteData.ids]) high.2.1,?_⟩
  intro free
  have a : (⟨v.addr,7,8⟩ : Patch) ∈ (jobs x b .site).map Phase.site.patch := by
    refine List.mem_map.mpr ⟨siteEntry v,List.mem_map_of_mem m,?_⟩
    change v.owner = none at free
    simp [siteEntry,free,Phase.patch]
  cases b <;> simp only [schedule,List.mem_append] <;> tauto

end DCH.Unified.Merger.SpineCore.Init
