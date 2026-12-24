module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.JoinedHeader
import Mathlib.Tactic

/-! A common frame for open and joined trims. It accounts for the exact
addresses returned to the allocator, even when packing reuses a cell. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open ColumnRay TwoPhaseEngine
open scoped Classical

structure Replacement (s t : State) (z y : SiteData) (f : Heap) (l r w : Word) : Prop where
  before : Split s.heap z.storage f
  read : ∃ p q, f.lookup z.addr = some (siteRow z p q l r w)
  after_ : ∃ p q, Split t.heap y.storage (f.insert z.addr (siteRow y p q l r w)) ∧
    Opening.Represents y p q
  closed : y.closed = true → ∃ c,
    SplitterFast.fastSplitter.closed y.handle y.entries c y.splitterPhi y.storage
  addr : y.addr = z.addr
  lo : y.lo = z.lo
  hi : y.hi = z.hi
  flags : Handoff.flags y = Handoff.flags z
  owner : y.owner = z.owner
  length : y.keys.length = y.inner.length
  sublist : y.inner.Sublist z.inner
  canonical : z.keys = Candidate.keys z.inner → y.keys = Candidate.keys y.inner

variable {s t : State} {z y : SiteData} {l r w p q : Word} {v : Loc}
  {pre post : List Loc} {back : Bool} {f : Heap} {x : Data} {sd : Bool}
  {xs ys : List SiteData}

namespace Replacement
variable (out : Replacement s t z y f l r w)
include out

theorem away {i : ℕ} (ne : i ≠ z.addr) (off : i ∉ z.storage)
    {row : Row} (rd : s.heap.lookup i = some row) : t.heap.lookup i = some row := by
  obtain ⟨_,_,part,_⟩ := out.after_
  rw [out.before.eq,Finmap.lookup_union_right off] at rd
  exact (swapSplit part).read ((Finmap.lookup_insert_of_ne _ ne).trans rd)

theorem domain :
    t.heap.keys = (s.heap.keys \ z.storage.keys) ∪ y.storage.keys ∧
    s.heap.keys \ t.heap.keys = z.storage.keys \ y.storage.keys := by
  obtain ⟨_,_,part,_⟩ := out.after_
  obtain ⟨_,_,rd⟩ := out.read
  have header := Finmap.mem_of_lookup_eq_some rd
  have old := out.before
  have dom : t.heap.keys = y.storage.keys ∪ f.keys := by
    rw [part.eq,Finmap.keys_union]
    have same (row : Row) : (f.insert z.addr row).keys = f.keys := by
      ext i
      rw [Finmap.mem_keys,Finmap.mem_insert,Finmap.mem_keys]
      exact ⟨fun h => h.elim (fun e => e.symm ▸ header) id,Or.inr⟩
    rw [same]
  have sep : Disjoint z.storage.keys f.keys :=
    Finset.disjoint_left.mpr fun i mi mf => old.sep _ (Finmap.mem_keys.mp mi) (Finmap.mem_keys.mp mf)
  rw [old.eq,Finmap.keys_union,dom]
  constructor <;> ext i <;> simp only [Finset.mem_union,Finset.mem_sdiff] <;>
    have off : i ∈ z.storage.keys → i ∉ f.keys := fun m => Finset.disjoint_left.mp sep m <;>
    tauto

theorem header : ∃ p q, t.heap.lookup y.addr = some (siteRow y p q l r w) ∧
    Opening.Represents y p q := by
  obtain ⟨p,q,part,tree⟩ := out.after_
  rw [out.addr]
  exact ⟨p,q,(swapSplit part).read (Finmap.lookup_insert _),tree⟩

theorem payload (nd : z.ids.Nodup) (src : StampedPayload x sd s.heap z l r) :
    StampedPayload x sd t.heap y l r := by
  obtain ⟨p,q,read,tree⟩ := out.header
  obtain ⟨_,_,part,_⟩ := out.after_
  refine ⟨fun _ _ rd => part.read rd,⟨p,q,w,read,tree⟩,out.closed,out.flags.trans src.flags,?_,
    out.owner.trans src.plain,out.length,out.sublist.trans src.inner⟩
  intro line hit
  rw [out.lo,out.hi] at hit
  have known : line.addr ∈ fixed z := by
    rcases hit with lo|hi
    · simp [fixed,show z.lo.line = some line from lo]
    simp [fixed,show z.hi.line = some line from hi]
  have ne : line.addr ≠ z.addr := by
    intro eq
    have sep := (List.nodup_append.mp (List.nodup_append.mp nd).1).1
    rcases hit with lo|hi
    · exact (List.nodup_append.mp (List.nodup_append.mp sep).1).2.2 z.addr
        (by simp) line.addr (by simp [show z.lo.line = some line from lo]) eq.symm
    exact (List.nodup_append.mp sep).2.2 z.addr (by simp) line.addr
      (by simp [show z.hi.line = some line from hi]) eq.symm
  exact out.away ne (fixed_off nd known) (src.lines line hit)

theorem outside {i : ℕ} (off : i ∉ z.ids)
    {row : Row} (rd : s.heap.lookup i = some row) : t.heap.lookup i = some row :=
  out.away (fun e => off (by simp [e,SiteData.ids]))
    (fun m => off (List.mem_append_right _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr m)))) rd

theorem queue
    (work : Worklist s.heap (xs ++ z::ys))
    (distinct : ((xs ++ z::ys).flatMap SiteData.ids).Nodup) :
    Worklist t.heap (xs ++ y::ys) := by
  induction xs with
  | nil =>
    obtain ⟨⟨_,_,_,_,a,b,hd,lo,hi⟩,rest⟩ := work
    rw [List.nil_append,List.flatMap_cons,List.nodup_append] at distinct
    obtain ⟨_,_,header⟩ := out.read
    have same : w = front (ys.map SiteData.addr) :=
      congrFun (Option.some.inj (((swapSplit out.before).read header).symm.trans hd)) 9
    have sep : z.addr ∉ [z.lo.addr,z.hi.addr] := by
      have nodup : (fixed z).Nodup := (List.nodup_append.mp distinct.1).1
      exact (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_append.mp
        (List.nodup_append.mp nodup).1).1).1).1
    obtain ⟨p',q',now,_⟩ := out.header
    rw [same] at now
    refine ⟨⟨p',q',l,r,a,b,now,?_,?_⟩,Phase.worklist_move rest ?_⟩
    · rw [out.lo]
      exact out.away (fun e => sep (by simp [e])) (fixed_off distinct.1 (by simp [fixed])) lo
    · rw [out.hi]
      exact out.away (fun e => sep (by simp [e])) (fixed_off distinct.1 (by simp [fixed])) hi
    exact fun i m _ rd => out.outside (fun h => distinct.2.2 i h i m rfl) rd
  | cons x xs ih =>
    rw [List.cons_append,List.flatMap_cons,List.nodup_append] at distinct
    obtain ⟨⟨a,b,c,d,e,h,hd,lo,hi⟩,rest⟩ := work
    have keep {i : ℕ} (mi : i ∈ x.ids) {row : Row} (rd : s.heap.lookup i = some row) :=
      out.outside (fun hit => distinct.2.2 _ mi _
        (List.mem_flatMap.mpr ⟨z,by simp,hit⟩) rfl) rd
    refine ⟨⟨a,b,c,d,e,h,?_,keep (by simp [SiteData.ids]) lo,
      keep (by simp [SiteData.ids]) hi⟩,ih rest distinct.2.1⟩
    change t.heap.lookup x.addr = some (siteRow x a b c d (front ((xs ++ y::ys).map SiteData.addr)))
    change s.heap.lookup x.addr = some (siteRow x a b c d (front ((xs ++ z::ys).map SiteData.addr))) at hd
    rw [List.map_append,List.map_cons,out.addr]
    rw [List.map_append,List.map_cons] at hd
    exact keep (by simp [SiteData.ids]) hd

theorem unique
    (distinct : ((xs ++ z::ys).flatMap SiteData.ids).Nodup)
    (live : ∀ i ∈ (xs ++ z::ys).flatMap SiteData.ids, i ∈ s.heap) :
    ((xs ++ y::ys).flatMap SiteData.ids).Nodup := by
  let rest := (xs.flatMap SiteData.ids ++ fixed z) ++ ys.flatMap SiteData.ids
  have reorder (x : SiteData) (same : fixed x = fixed z) :
      ((xs ++ x::ys).flatMap SiteData.ids).Perm (rest ++ x.storage.keys.toList) := by
    unfold rest
    rw [List.flatMap_append,List.flatMap_cons,
      show x.ids = fixed z ++ x.storage.keys.toList by rw [←same];rfl]
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)
  have orig := reorder z rfl
  have nd := List.nodup_append.mp (orig.nodup_iff.mp distinct)
  refine (reorder y (by simp [fixed,out.addr,out.lo,out.hi,out.owner])).nodup_iff.mpr
    (List.nodup_append.mpr ⟨nd.1,Finset.nodup_toList _,?_⟩)
  obtain ⟨_,_,part,_⟩ := out.after_
  intro i mi j mj eq
  subst j
  have off : i ∉ z.storage := fun m => nd.2.2 _ mi _
    (Finset.mem_toList.mpr (Finmap.mem_keys.mpr m)) rfl
  have mem := live i (orig.symm.subset (List.mem_append_left _ mi))
  rw [out.before.eq] at mem
  exact part.sep _ (Finmap.mem_keys.mp (Finset.mem_toList.mp mj))
    (Finmap.mem_insert.mpr (.inr ((Finmap.mem_union.mp mem).resolve_left off)))

end Replacement
end DCH.Unified.Merger.PhysMergerFinal.Start.Trim
