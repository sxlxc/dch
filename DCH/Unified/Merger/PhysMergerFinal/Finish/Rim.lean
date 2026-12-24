module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Recovery
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Fate
import all DCH.Unified.Merger.DisjointCoreWindow.HistoricalCrossed
import Mathlib.Tactic

/-! The two interior padding vertices of either lane are on the
combined hull. The two exterior vertices cannot occur strictly between
two columns of the lane. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


open CertRefine.PerturbBridge (guardPt wrap)
open Set

private theorem guards_visible (I : Inputs) (K : Finset Point) :
    ∀ᶠ τ in levels, ∀ e,
      (guardPt .inner e).eval τ ∈ (painted τ I K).visible ∧
      (guardPt .gate e).eval τ ∈ (painted τ I K).visible := by
  let U := I.points ∪ K
  have sub : I.points ⊆ U := Finset.subset_union_left
  filter_upwards [supported U] with τ sup
  obtain ⟨hs,C,hc⟩ := sup
  let f := Tie.guards τ.1
  let A := f.pad I
  have mem (p : Point) (m : p ∈ (f.visible I.visible)) :
      C.top A K p ∈ (painted τ I K).visible := by
    unfold painted
    rw [PosState.painted_eq I K hc,C.visible (Tie.confined f sub) (Tie.guarded hs sub),hs.visible sub]
    exact List.mem_map_of_mem m
  have inner (p : Point) (m : p = f.inner.left ∨ p = f.inner.right) :
      Tie.image τ.2 ⟨p,.high⟩ ∈ (painted τ I K).visible := by
    have left : p ∈ A.left := by
      rcases m with rfl|rfl <;> simp [A,Rim.Frame.pad,Rim.Frame.left,Rim.Ends.wrap]
    have fresh : p ∉ K := by
      intro bad
      obtain ⟨a,b⟩ := hs.a.fresh.absent (Finset.mem_union_right I.points bad)
      exact m.elim a b
    have vis : p ∈ f.visible I.visible := by
      rcases m with rfl|rfl <;> simp [Rim.Frame.visible,Rim.Ends.wrap]
    simpa [Tie.Coding.top,Tie.key,Tie.leader,left,fresh,Tie.mark,hc] using mem p vis
  have gate (p : Point) (m : p = f.gate.left ∨ p = f.gate.right) :
      Tie.image τ.2 ⟨p,.right⟩ ∈ (painted τ I K).visible := by
    have absent : p ∉ A.left := History.gate_only_right hs sub m
    have right : p ∈ A.right := by
      rcases m with rfl|rfl <;> simp [A,Rim.Frame.pad,Rim.Frame.right,Rim.Ends.wrap]
    have vis : p ∈ f.visible I.visible := by
      rcases m with rfl|rfl <;> simp [Rim.Frame.visible,Rim.Ends.wrap]
    simpa [Tie.Coding.top,Tie.key,Tie.leader,absent,right,Tie.mark,hc] using mem p vis
  intro e
  cases e
  · exact ⟨inner _ (.inl rfl),gate _ (.inl rfl)⟩
  exact ⟨inner _ (.inr rfl),gate _ (.inr rfl)⟩

private theorem central {l : Tie.Layer} {ps : List TaggedPoint} {τ : Params} {v : TaggedPoint}
    (mem : v ∈ wrap l ps)
    (ord : ((wrap l ps).map (TaggedPoint.eval τ)).Pairwise (fun a b => a.1 < b.1))
    (inside : InnerSpan ((wrap l ps).map (TaggedPoint.eval τ)) (v.eval τ).1) :
    v ∈ ps := by
  simp only [wrap,List.map_cons,List.map_append,List.map_nil] at mem ord inside
  obtain ⟨⟨p,hp,lo⟩,q,hq,hi⟩ := inside
  rcases List.mem_cons.mp mem with rfl|m
  · rcases List.mem_cons.mp hp with rfl|h
    · exact (lt_irrefl _ lo).elim
    exact (lo.asymm ((List.pairwise_cons.mp ord).1 _ h)).elim
  rcases List.mem_append.mp m with hit|last
  · exact hit
  obtain rfl := List.mem_singleton.mp last
  rcases List.mem_cons.mp hq with rfl|h
  · exact (hi.asymm ((List.pairwise_cons.mp ord).1 _ (List.mem_append_right _ List.mem_cons_self))).elim
  rcases List.mem_append.mp h with hit|last
  · exact (hi.asymm ((List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.2
      _ hit _ List.mem_cons_self)).elim
  obtain rfl := List.mem_singleton.mp last
  exact (lt_irrefl _ hi).elim

theorem visible_padding (I : Inputs) (K : Finset Point) (d : Bool) :
    ∀ᶠ τ in levels, ∀ v : Loc, v.point ∈ source I K d → v.virtual ≠ false →
      let lane := (source I K d).map (TaggedPoint.eval τ)
      lane.Pairwise (fun a b => a.1 < b.1) → InnerSpan lane (v.eval τ).1 →
        v.eval τ ∈ (painted τ I K).visible := by
  filter_upwards [guards_visible I K] with τ guard
  intro v mem tag lane ord span
  cases d
  · have mid := central mem ord span
    simp only [wrap,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,List.mem_map] at mid
    rcases mid with h|⟨p,_,h⟩|h
    · rw [Loc.eval,h];exact (guard false).1
    · apply (tag _).elim
      by_cases m : p ∈ K <;> simp [Loc.virtual,←h,real,m]
    rw [Loc.eval,h];exact (guard true).1
  have mid := central mem ord span
  simp only [wrap,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,List.mem_map] at mid
  rcases mid with h|⟨p,_,h⟩|h
  · rw [Loc.eval,h];exact (guard false).2
  · exact (tag (by rw [Loc.virtual,←h];rfl)).elim
  rw [Loc.eval,h];exact (guard true).2

end DCH.Unified.Merger.PhysMergerFinal.Finish
