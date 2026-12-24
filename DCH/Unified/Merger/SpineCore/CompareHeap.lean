module
public import DCH.Unified.Merger.SpineCore.CompareMath
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Compare
open DisjointCoreCreate.Bridge
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {v p q : Loc} {d : Bool} {t : Params} {A I : Inputs} {b : BoundRec} {z : SiteData}

structure Access (x : Data) (k : Heap) : Prop where
  cache : ∀ v, x.hitPoint v → CachedAt k v
  adj : ∀ d p q, Consecutive (x.lane d) p q → ∀ high, Adj k high p q
  bound : ∀ z ∈ x.both, ∀ b ∈ [z.lo,z.hi], Bound k b ∧ b.vertex ∈ x.all ∧
    ∀ l ∈ b.line, Ray k l ∧ l.a ∈ x.all ∧ l.b ∈ x.all ∧
      (∀ a ∈ l.hitA, x.hitPoint a) ∧ ∀ a ∈ l.hitB, x.hitPoint a

theorem viewAccess (live : ViewGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split k h f) : Access x k := by
  have loc {v : Loc} (m : v ∈ x.all) {row} (lk : base.lookup v.addr = some row) :=
    sp.read (Extract.view_read_mask live mask m (live.placed.loc v (List.mem_toFinset.mpr m) row lk))
  constructor
  · intro v m
    rcases m with m|⟨c,mc,eq⟩
    · obtain ⟨_,lk,same⟩ := mask.read (live.placed.cache v (List.mem_toFinset.mpr m))
      exact ⟨_,sp.read lk,same 0 (by decide),same 1 (by decide),same 2 (by decide)⟩
    obtain ⟨d,n⟩ : ∃ d, c ∈ x.cuts d :=
      (List.mem_append.mp mc).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
    obtain ⟨l,u⟩ := cut_ends live.graph n
    have hit : base.lookup v.cache = some (cutPointRow v.point) := by
      rcases eq with rfl|rfl <;> assumption
    have mem : v.cache ∈ c.ids := by rcases eq with rfl|rfl <;> simp [Cut.ids]
    obtain ⟨_,lk,same⟩ := mask.read (live.cut_keep (List.mem_flatMap.mpr ⟨_,mc,mem⟩) hit)
    exact ⟨_,sp.read lk,same 0 (by decide),same 1 (by decide),same 2 (by decide)⟩
  · intro d p q pair high
    obtain ⟨⟨_,l,a⟩,_,u,b⟩ := DisjointCoreCreate.Back.link (live.graph.lanes d) pair
    have mp := inAll pair.mem.1
    have mq := inAll pair.mem.2
    obtain ⟨_,_,lp,cp,_⟩ := live.graph.baseRows mp
    obtain ⟨_,_,lq,cq,_⟩ := live.graph.baseRows mq
    cases high
    · exact ⟨⟨_,loc mq u,b⟩,_,loc mp lp,cp⟩
    exact ⟨⟨_,loc mp l,a⟩,_,loc mq lq,cq⟩
  intro z m b n
  have keep {i row} (a : i ∈ z.ids) (lk : base.lookup i = some row) :=
    mask.read (ViewPlacement.internal live.graph live.placed
      (.inr (List.mem_flatMap.mpr ⟨_,m,a⟩)) lk)
  obtain ⟨d,mem⟩ : ∃ d, z ∈ x.archive d :=
    (List.mem_append.mp m).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp mem
  have stored : b.stored x base := by
    have row := (live.graph.resident d).rows i hi
    simp only [e] at row
    simp only [List.mem_cons,List.not_mem_nil,or_false] at n
    rcases n with rfl|rfl
    · exact row.2.1
    exact row.2.2.1
  obtain ⟨_,lk,same⟩ := keep (by simp at n;rcases n with rfl|rfl <;> simp [SiteData.ids]) stored.2.1
  refine ⟨⟨_,sp.read lk,same 0 (by decide),same 1 (by decide),same 2 (by decide),
    same 4 (by decide)⟩,stored.1,?_⟩
  intro l ml
  obtain ⟨a,c,hit,src,rest⟩ := stored.2.2 l ml
  have mid : l.addr ∈ z.ids := by
    change b.line = some l at ml
    simp at n
    rcases n with rfl|rfl <;> simp [SiteData.ids,ml]
  obtain ⟨_,rd,eq⟩ := keep mid hit
  exact ⟨⟨_,sp.read rd,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),
    eq 3 (by decide)⟩,a,c,src.point,rest⟩
theorem access (live : LiveGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split k h f) : Access x k :=
  viewAccess live.view mask sp

end Compare

end DCH.Unified.Merger.SpineCore.Init
