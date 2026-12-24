module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenFormatStep
import Mathlib.Tactic

/-! The two links of a reversed wing are installed together. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open TwoPhaseEngine Fusion MergerBands
open Refine (StackRows stackHead)
open DCH.Unified.JoinDelete
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace WingChain
variable {s t : Small} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}

open CutList
variable {i j : Fin 10}

def beginAt (zs : List SiteData) := optPtr (zs.head?.map SiteData.addr)
def endAt (zs : List SiteData) := optPtr (zs.getLast?.map SiteData.addr)

def Chain (h : Heap) (i j : Fin 10) (zs : List SiteData) :=
  ∀ pre z post, zs = pre ++ z :: post → ∃ row, h.lookup z.addr = some row ∧
    row i = endAt pre ∧ row j = beginAt post

theorem begin_rev (zs : List SiteData) : beginAt zs.reverse = endAt zs := by
  simp [beginAt,endAt]

theorem end_rev (zs : List SiteData) : endAt zs.reverse = beginAt zs := by
  simp [beginAt,endAt]

theorem hd_eq (zs : List SiteData) : hd zs = beginAt zs := by cases zs <;> rfl

theorem flipped.atSite (rows : flipped h p (ys ++ z::xs)) :
    h.lookup z.addr = some (siteRow z (hd xs)
      ((ys.getLast?.map fun w => Word.ptr w.addr).getD p) (hd xs)
      ((ys.getLast?.map fun w => Word.ptr w.addr).getD p)) := by
  induction ys generalizing p with
  | nil => exact rows.1
  | cons w ys ih =>
    have next := ih (p:=.ptr w.addr) rows.2
    cases ys <;> simpa [List.getLast?_cons] using next

theorem flipped.header (rows : flipped h .nil zs.reverse) (eq : zs = xs ++ z::ys) :
    h.lookup z.addr = some (siteRow z (endAt xs) (beginAt ys) (endAt xs) (beginAt ys)) := by
  rw [eq,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at rows
  rw [←begin_rev xs,←end_rev ys,←hd_eq xs.reverse]
  have rd := rows.atSite
  unfold endAt
  cases he : ys.reverse.getLast? <;> simpa [he] using rd

theorem flipped.links (rows : flipped h .nil zs.reverse) :
    Chain h 0 1 zs ∧ Chain h 7 8 zs := by
  constructor <;> intro xs z ys eq <;> exact ⟨_,rows.header eq,rfl,rfl⟩

theorem end_cons (xs : List SiteData) (z : SiteData) : endAt (xs ++ [z]) = .ptr z.addr := by
  simp [endAt,List.getLast?_append]

theorem Chain.walk (rows : Chain h 0 1 zs) (eq : zs = xs ++ ys) :
    Normal.Predecessors h (endAt xs) (ys.map SiteData.addr) ∧
      ArchivePath.Walk h 1 (ys.map SiteData.addr) := by
  induction ys generalizing xs with
  | nil => exact ⟨trivial,trivial⟩
  | cons z ys ih =>
    obtain ⟨r,lk,a,b⟩ := rows xs z ys eq
    have next := ih (xs:=xs++[z]) (by simpa using eq)
    rw [end_cons] at next
    have same : beginAt ys = front (ys.map SiteData.addr) := by cases ys <;> rfl
    exact ⟨⟨⟨_,lk,a⟩,next.1⟩,⟨⟨_,lk,b.trans same⟩,next.2⟩⟩

theorem linked (a : Clean g z) (m : z ∈ zs) (nd : (zs.flatMap SiteData.ids).Nodup)
    (rows : flipped h .nil zs.reverse)
    (away : ∀ i ∉ zs.map SiteData.addr, h.lookup i = g.lookup i) : LinkedSite h z := by
  have fixed (i) (hit : i ∈ contentKeys z) : h.lookup i = g.lookup i := by
    apply away
    intro near
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp near

    have dis := (List.nodup_append.mp ((split_all _).nodup_iff.mp nd)).2.2
    exact dis _ (List.mem_flatMap.mpr ⟨w,mw,by simp [controlKeys]⟩) _
      (List.mem_flatMap.mpr ⟨z,m,hit⟩) rfl
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem m
  refine ⟨⟨_,_,_,_,rows.header eq⟩,
    (fixed _ (by simp [contentKeys])).trans a.low,(fixed _ (by simp [contentKeys])).trans a.high,
    ?_,?_,a.suspended.1,a.suspended.2⟩
  · intro l hit
    refine (fixed _ ?_).trans (a.lines _ hit)
    rcases hit with lo|hi
    · simp [contentKeys,show z.lo.line = some l from lo]
    simp [contentKeys,show z.hi.line = some l from hi]
  intro i r read
  exact (fixed _ (List.mem_append_right _ (Finset.mem_toList.mpr
    (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read))))).trans (a.tree _ _ read)

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
