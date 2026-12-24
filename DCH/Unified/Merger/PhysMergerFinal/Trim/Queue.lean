module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Frame
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalQueue
import Mathlib.Tactic

/-! Trimming in place preserves the linked worklist, including all
predecessors and successors of the updated header. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open ColumnRay TwoPhaseEngine
open scoped Classical

variable {s t : State} {z y : SiteData} {l r w p q : Word} {v : Loc}
  {pre post : List Loc} {back : Bool} {f : Heap}
  {xs ys : List SiteData}

def fixed (z : SiteData) :=
  [z.addr,z.lo.addr,z.hi.addr] ++ (z.lo.line.map Line.addr).toList ++
    (z.hi.line.map Line.addr).toList ++ (z.owner.map OwnerRec.addr).toList

theorem fixed_off (nd : z.ids.Nodup) {i : ℕ} (mi : i ∈ fixed z) : i ∉ z.storage :=
  fun m => (List.nodup_append.mp nd).2.2 _ mi _
    (Finset.mem_toList.mpr (Finmap.mem_keys.mpr m)) rfl

namespace Result
variable (out : Result s t z y back pre post f l r w)
include out

theorem outside (old : Split s.heap z.storage f) {i : ℕ} (off : i ∉ z.ids)
    {row : Row} (rd : s.heap.lookup i = some row) : t.heap.lookup i = some row :=
  out.away old (fun e => off (by simp [e,SiteData.ids]))
    (fun m => off (List.mem_append_right _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr m)))) rd

theorem queue (old : Split s.heap z.storage f) (header : f.lookup z.addr = some (siteRow z p q l r w))
    (work : Worklist s.heap (xs ++ z::ys))
    (distinct : ((xs ++ z::ys).flatMap SiteData.ids).Nodup) :
    Worklist t.heap (xs ++ y::ys) := by
  induction xs with
  | nil =>
    obtain ⟨⟨_,_,_,_,a,b,hd,lo,hi⟩,rest⟩ := work
    rw [List.nil_append,List.flatMap_cons,List.nodup_append] at distinct
    have same : w = front (ys.map SiteData.addr) :=
      congrFun (Option.some.inj (((swapSplit old).read header).symm.trans hd)) 9
    have sep : z.addr ∉ [z.lo.addr,z.hi.addr] := by
      have nodup : (fixed z).Nodup := (List.nodup_append.mp distinct.1).1
      exact (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_append.mp
        (List.nodup_append.mp nodup).1).1).1).1
    obtain ⟨p',q',now,_⟩ := out.header
    rw [same] at now
    refine ⟨⟨p',q',l,r,a,b,now,?_,?_⟩,Phase.worklist_move rest ?_⟩
    · rw [out.unchanged.2.1]
      exact out.away old (fun e => sep (by simp [e])) (fixed_off distinct.1 (by simp [fixed])) lo
    · rw [out.unchanged.2.2.1]
      exact out.away old (fun e => sep (by simp [e])) (fixed_off distinct.1 (by simp [fixed])) hi
    exact fun i m _ rd => out.outside old (fun h => distinct.2.2 i h i m rfl) rd
  | cons x xs ih =>
    rw [List.cons_append,List.flatMap_cons,List.nodup_append] at distinct
    obtain ⟨⟨a,b,c,d,e,h,hd,lo,hi⟩,rest⟩ := work
    have keep {i : ℕ} (mi : i ∈ x.ids) {row : Row} (rd : s.heap.lookup i = some row) :=
      out.outside old (fun hit => distinct.2.2 _ mi _
        (List.mem_flatMap.mpr ⟨z,by simp,hit⟩) rfl) rd
    refine ⟨⟨a,b,c,d,e,h,?_,keep (by simp [SiteData.ids]) lo,
      keep (by simp [SiteData.ids]) hi⟩,ih rest distinct.2.1⟩
    change t.heap.lookup x.addr = some (siteRow x a b c d (front ((xs ++ y::ys).map SiteData.addr)))
    change s.heap.lookup x.addr = some (siteRow x a b c d (front ((xs ++ z::ys).map SiteData.addr))) at hd
    rw [List.map_append,List.map_cons,out.unchanged.1]
    rw [List.map_append,List.map_cons] at hd
    exact keep (by simp [SiteData.ids]) hd

theorem unique (old : Split s.heap z.storage f)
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
  refine (reorder y (by rw [out.shape];rfl)).nodup_iff.mpr
    (List.nodup_append.mpr ⟨nd.1,Finset.nodup_toList _,?_⟩)
  obtain ⟨_,_,_,_,_,part⟩ := out.tree
  intro i mi j mj eq
  subst j
  have off : i ∉ z.storage := fun m => nd.2.2 _ mi _
    (Finset.mem_toList.mpr (Finmap.mem_keys.mpr m)) rfl
  have mem := live i (orig.symm.subset (List.mem_append_left _ mi))
  rw [old.eq] at mem
  exact part.sep _ (Finmap.mem_keys.mp (Finset.mem_toList.mp mj))
    (Finmap.mem_insert.mpr (.inr ((Finmap.mem_union.mp mem).resolve_left off)))

end Result
end DCH.Unified.Merger.PhysMergerFinal.Start.Trim
