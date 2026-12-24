module
public import DCH.Unified.Merger.PhysMergerFinal.Retire.Indexed
import Mathlib.Tactic

/-! Effect on other stationary and reverse cells. Their contents stay in
place, even for the predecessor whose worklist link was updated. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Retire
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)


open CutList
variable {s t : State} {pre post : List SiteData} {x : Data} {sd : Bool}
  {z y : SiteData} {l r : Word} {h g : Heap} {next : Word}

theorem Relink.header (a : Relink h g pre next) {p q w : Word}
    (hd : h.lookup y.addr = some (siteRow y p q l r w)) :
    ∃ v, g.lookup y.addr = some (siteRow y p q l r v) := by
  rcases a with ⟨_,rfl⟩|⟨_,v,_,_,rd,rfl⟩
  · exact ⟨_,hd⟩
  by_cases eq : y.addr = v.addr
  · rw [←eq] at rd ⊢
    rw [Finmap.lookup_insert,Option.some.inj (rd.symm.trans hd)]
    refine ⟨next,congrArg some ?_⟩
    funext j
    fin_cases j <;> rfl
  exact ⟨_,(Finmap.lookup_insert_of_ne _ eq).trans hd⟩

theorem Result.indexed (a : Result s t z post)
    (head : bankRegs t 16 = front (post.map SiteData.addr))
    (nd : (post.flatMap SiteData.ids).Nodup) : Indexed s t [] z post :=
  ⟨⟨_,a.deleted,.inl ⟨rfl,rfl⟩⟩,a.work,nd,head,a.head,fun j ne _ => a.saved_other j ne⟩

namespace Indexed

variable (a : Indexed s t pre z post)
  (nd : ((pre ++ z::post).flatMap SiteData.ids).Nodup)
  (mem : y ∈ pre ++ post)

include a

theorem outside {i : ℕ} (off : i ∉ (pre ++ z::post).flatMap SiteData.ids) :
    t.heap.lookup i = s.heap.lookup i := by
  refine a.away (fun mi => off (List.mem_flatMap.mpr ⟨z,by simp,mi⟩)) ?_
  intro v mv e
  exact off (List.mem_flatMap.mpr ⟨v,List.mem_append_left _ mv,by simp [SiteData.ids,e]⟩)

include nd mem

omit a in
theorem apart {i : ℕ} (m : i ∈ y.ids) : i ∉ z.ids := by
  rw [List.flatMap_append,List.flatMap_cons,List.nodup_append] at nd
  rcases List.mem_append.mp mem with left|right
  · exact fun h => nd.2.2 i (List.mem_flatMap.mpr ⟨y,left,m⟩) _
      (List.mem_append_left _ h) rfl
  exact fun h => (List.nodup_append.mp nd.2.1).2.2 _ h _
    (List.mem_flatMap.mpr ⟨y,right,m⟩) rfl

theorem contents (i : ℕ) (m : i ∈ contentKeys y) : t.heap.lookup i = s.heap.lookup i := by
  have keep := (split_keys _).mem_iff.mpr (List.mem_append_right _ m)
  refine a.away (apart nd mem keep) ?_
  have sep := (List.nodup_append.mp ((split_all _).nodup_iff.mp a.unique)).2.2
  intro v mv eq
  exact sep _ (List.mem_flatMap.mpr ⟨v,List.mem_append_left _ mv,List.mem_cons_self⟩)
    _ (List.mem_flatMap.mpr ⟨y,mem,m⟩) eq.symm

theorem closed (src : ClosedSite x s.heap y) : ClosedSite x t.heap y :=
  closed_transfer src (a.contents nd mem)

theorem payload (src : StampedPayload x sd s.heap y l r) :
    StampedPayload x sd t.heap y l r := by
  obtain ⟨g,drop,link⟩ := a.effects
  obtain ⟨p,q,w,hd,tree⟩ := src.header
  obtain ⟨v,now⟩ := link.header ((drop.away _ (apart nd mem (by simp [SiteData.ids]))).trans hd)
  refine ⟨?_,⟨p,q,v,now,tree⟩,src.closed,src.flags,?_,src.plain,src.length,src.inner⟩
  · intro i row rd
    exact (a.contents nd mem _ (List.mem_append_right _
      (Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))))).trans
      (src.storage _ _ rd)
  intro line hit
  refine (a.contents nd mem _ ?_).trans (src.lines _ hit)
  rcases hit with lo|hi
  · simp [contentKeys,show y.lo.line = some line from lo]
  simp [contentKeys,show y.hi.line = some line from hi]

end Indexed

end DCH.Unified.Merger.PhysMergerFinal.Start.Retire
