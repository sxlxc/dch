module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeFeeds
public import DCH.Unified.Merger.TwoPhaseEngine.StackWeave
import Mathlib.Tactic

/-! Archive normalization preserves the alternating thread, segment boundaries and each geometric witness. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open CertRefine hiding Program Mem Row
open FingerTree24Mut (Step)
open SplitterFast TwoPhaseEngine Fusion
open DCH.Unified.JoinDelete
open scoped Classical

variable {s t : State} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

open PerturbCmp Overlay MergerBands ArchiveWindow Exchange PhysMergerStep Second
variable {S T U : Finset Point} {H L : Finset Shortcut} {tab : CandidateTable T}
  {τ : Params} {bs : List (SiteBand S T H)} {sta edit : List SiteData}
  {fresh : List (Bool × SiteData)} {d : Bool}

theorem model {i j : SiteEnd T S L} {cs : HeldSites tab i j} (ok : aligned τ cs zs)
    (change : List.Forall₂ Change zs ys) : aligned τ cs ys := by
  induction cs generalizing zs ys with
  | done => change zs = [] at ok;subst zs;cases change;rfl
  | step _ _ ih =>
    cases change with
    | nil => contradiction
    | cons first rest =>
      obtain ⟨_,_,_,rfl,_⟩ := first
      obtain ⟨l,r,rows,tail⟩ := ok
      exact ⟨l,r,rows,ih tail rest⟩

theorem reverse_rows {tail : List (Bool × SiteData)} (change : List.Forall₂ Change zs ys)
    (before : Follows d (zs.map (Prod.mk true) ++ tail)) :
    Follows d (ys.map (Prod.mk true) ++ tail) := by
  induction change generalizing d with
  | nil => exact before
  | cons first _ ih =>
    obtain ⟨_,_,_,rfl,_⟩ := first
    rw [List.map_cons,List.cons_append] at before ⊢
    cases before with
    | step free tail => exact .step free (ih tail)

theorem groups {segs : List (HeldSegment S L tab)} {gs : List (List SiteData)}
    (ok : segs.Forall₂ (Group τ U) gs)
    (change : List.Forall₂ Change gs.flatten ys) :
    ∃ us, us.flatten = ys ∧ segs.Forall₂ (Group τ U) us := by
  induction ok generalizing ys with
  | nil => cases change;exact ⟨[],rfl,.nil⟩
  | cons group _ ih =>
    rw [List.flatten_cons] at change
    obtain ⟨l,r,rfl,one,two⟩ := Archive.split_rows change
    obtain ⟨us,rfl,rest⟩ := ih two
    exact ⟨l::us,rfl,.cons ⟨model group.1 one,group.2.1,
      fun tail follow => reverse_rows one (group.2.2 _ follow)⟩ rest⟩

theorem thread (follow : Follows d fresh)
    (left : List.Forall₂ Change (stream false fresh) xs)
    (right : List.Forall₂ Change (stream true fresh) ys) :
    ∃ rows, Follows d rows ∧ rows.map Prod.fst = fresh.map Prod.fst ∧
      stream false rows = xs ∧ stream true rows = ys ∧
      List.Forall₂ Change (fresh.map Prod.snd) (rows.map Prod.snd) := by
  induction follow generalizing xs ys with
  | done => cases left;cases right;exact ⟨[],.done _,rfl,rfl,rfl,.nil⟩
  | @step d z rest free tail ih =>
    cases d
    · change List.Forall₂ Change (z :: stream false rest) xs at left
      cases left with
      | @cons _ y _ _ first next =>
        obtain ⟨rows,run,ord,l,r,changes⟩ := ih next right
        refine ⟨(false,y)::rows,?_,congrArg (false :: ·) ord,congrArg (y :: ·) l,r,.cons first changes⟩
        obtain ⟨_,_,_,rfl,_⟩ := first
        exact .step free run
    change List.Forall₂ Change (z :: stream true rest) ys at right
    cases right with
    | @cons _ y _ _ first next =>
      obtain ⟨rows,run,ord,l,r,changes⟩ := ih left next
      refine ⟨(true,y)::rows,?_,congrArg (true :: ·) ord,l,congrArg (y :: ·) r,.cons first changes⟩
      obtain ⟨_,_,_,rfl,_⟩ := first
      exact .step free run

theorem woven {op : Opposite (K:=L) tab bs}
    (before : Woven τ U op sta edit fresh) (follows : Follows d fresh)
    (left : List.Forall₂ Change sta xs) (right : List.Forall₂ Change edit ys) :
    ∃ rows, Woven τ U op xs ys rows ∧ Follows d rows ∧
      List.Forall₂ Change (fresh.map Prod.snd) (rows.map Prod.snd) := by
  obtain ⟨⟨ord,l,r⟩,gs,rfl,ok⟩ := before
  obtain ⟨rows,run,order,one,two,changes⟩ := thread follows (l.symm ▸ left) (r.symm ▸ right)
  exact ⟨rows,⟨⟨order.trans ord,one,two⟩,groups ok right⟩,run,changes⟩

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
