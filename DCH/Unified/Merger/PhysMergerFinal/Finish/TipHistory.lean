module
public import DCH.Unified.Merger.PhysMergerFinal.HistoricalReady
import Mathlib.Tactic

/-! Historical support for the updated guard algorithm. A lost defining point remains outside the shrinking hull. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Name)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {x y : Data} {h : Heap} {D : Directory} {d : Bool}

structure TipHistory (x : Data) (I : Inputs) (K : Finset Point) : Prop where
  history : ∀ d, HistoricalTips x I K d

theorem TipHistory.of_chords (_logical : Logical x I K u) (chords : ∀ d, Chords x d) :
    TipHistory x I K where
  history d := historical_of_chords (chords d)

theorem TipHistory.transfer (data : TipHistory x I K)
    (a : HistoricalLayout x root I K u h) (b : HistoricalLayout y root I K u h) :
    TipHistory y I K where
  history d := by
    apply (data.history d).renew ((b.logical.sources _).trans (a.logical.sources _).symm)
    intro c mc q mq
    obtain ⟨z,mz,west,east⟩ := a.cut_fields b mc
    exact .inr ⟨z,mz,by rwa [west,east]⟩

variable {b flip : Bool} {p : Point} {xs : List Point} {f owned ext : Heap}
  {s : ArchivePath.State} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)}
  {l r : List ℕ} {vs : List Loc}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)
  (out : Forecast x y I J K G b flip a lo hi xs vs)

include post out in
theorem TipHistory.guard_rows (data : TipHistory x I K)
    (edit : PerturbedEdit I K b p xs J G flip) (pts : vs.map Loc.point = packet flip b xs) :
    Passage.Adjusted y (repaired ext lo a.pivot hi vs) lo a.pivot hi vs :=
  out.adjusted_history post edit pts (data.history b)

theorem TipHistory.guarded (data : TipHistory x I K)
    (layout : HistoricalLayout x root I K u h) : Guarded root I K u h := by
  intro b p xs J G flip edit _ f s owned ext y a lo hi rows l r z vs post model pts _
  have now : HistoricalLayout y root I K u h := ⟨post.full (.of_physical layout.physical layout.header),post.logical,post.header⟩
  exact (data.transfer layout now).guard_rows post model edit pts

theorem TipHistory.ready (data : TipHistory x I K)
    (layout : HistoricalLayout x root I K u h) (rep : SpineCoreRep D root I K u k h) :
    Ready D root I K u k h :=
  ⟨rep,data.guarded layout⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
