module

public import DCH.Merger.ScanContact
public import DCH.Merger.Machine.LostEqualitySupportInput

/-! Tag the outgoing clipped edges in a single merge of the two
increasing threads. Each step advances one source shell or emits one
vertex label. The same loop runs on a replacement interval. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay CertificateDifference Cslib.Algorithms.Lean
open scoped Classical

variable {S T U : Finset Point} {G : Finset Shortcut} {L : List Point} {q : Point}
  {xs ys : List Physical.Cell} {a b : Physical.Cell}

abbrev EdgeNames := Option (ℕ × ℕ)

def namesOf (a b : Physical.Cell) : EdgeNames := some (a.addr,b.addr)

def NamesAt (xs : List Physical.Cell) (p : Point) (s : EdgeNames) : Prop :=
  ∀ a b, Sweep.SourceEdge xs a b → p.1∈Set.Ico a.point.1 b.point.1 → s=namesOf a b

def sortedCells (xs : List Physical.Cell) := xs.Pairwise fun u v => u.point.1<v.point.1
def sortedView (ps : List Point) := ps.Pairwise fun u v => u.1<v.1

theorem source_cons {c : Physical.Cell} (s : Sweep.SourceEdge (c::xs) a b) :
    (c=a ∧ Sweep.tip c xs=b) ∨ Sweep.SourceEdge xs a b := by
  obtain ⟨pre,tail,eq,end_⟩ := s
  cases pre with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at eq
    exact .inl ⟨eq.1,by rw [eq.1,eq.2];exact end_⟩
  | cons d pre => exact .inr ⟨pre,tail,(List.cons.inj eq).2,end_⟩

theorem next_names {a b : Physical.Cell} {x : EdgeNames} (h : NamesAt (b::xs) q x)
    (before : b.point.1≤q.1) : NamesAt (a::b::xs) q x := by
  intro u v s col
  rcases source_cons s with ⟨_,e⟩|t
  · change b=v at e
    exact (col.2.not_ge (e ▸ before)).elim
  exact h u v t col

private theorem first_names {a b : Physical.Cell} (ord : sortedCells (a::b::xs)) (lt : q.1<b.point.1) :
    NamesAt (a::b::xs) q (namesOf a b) := by
  intro u v s col
  rcases source_cons s with ⟨rfl,e⟩|t
  · change b=v at e
    rw [e]
  rcases List.mem_cons.mp t.members.1 with rfl|hu
  · exact (lt.not_ge col.1).elim
  exact (lt.not_ge (((List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1 _ hu).le.trans col.1)).elim

theorem names_lift {tags : List EdgeNames} (ok : List.Forall₂ (NamesAt xs) L tags)
    (to_ : ∀p∈L,∀tag, NamesAt xs p tag → NamesAt ys p tag) :
    List.Forall₂ (NamesAt ys) L tags := by
  induction ok with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (to_ _ List.mem_cons_self _ h) (ih (fun p m => to_ p (.tail _ m)))

/-- Eight units for testing and advancing a source pair. Twelve for
testing the columns, reading two names, allocating an output item and
advancing the view. Null entries at the terminal need no source read. -/
def labelView : List Physical.Cell → List Point → TimeM ℕ (List EdgeNames)
  | _,[] => do
    TimeM.tick 1
    pure []
  | a::b::rest,p::ps => do
    if b.point.1≤p.1 then
      TimeM.tick 8
      labelView (b::rest) (p::ps)
    else
      TimeM.tick 12
      let labels ← labelView (a::b::rest) ps
      pure (namesOf a b::labels)
  | src,_::ps => do
    TimeM.tick 4
    let labels ← labelView src ps
    pure (none::labels)
termination_by src ps => src.length+ps.length
decreasing_by all_goals simp

theorem labelView_exact (src : List Physical.Cell) (ps : List Point)
    (ord : sortedCells src) (up : sortedView ps) :
    List.Forall₂ (NamesAt src) ps (labelView src ps).ret ∧
      (labelView src ps).time ≤ 8*src.length+12*ps.length+1 := by
  induction src,ps using labelView.induct with
  | case1 => simp [labelView]
  | case2 a b rest p ps passed ih =>
    obtain ⟨tags,cost⟩ := ih (List.pairwise_cons.mp ord).2 up
    simp only [labelView,passed,↓reduceIte,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,List.length_cons]
    refine ⟨?_,by simp only [List.length_cons] at cost;omega⟩
    apply names_lift tags
    intro z m _ h
    apply next_names h
    rcases List.mem_cons.mp m with rfl|mz
    · exact passed
    exact passed.trans ((List.pairwise_cons.mp up).1 _ mz).le
  | case3 a b rest p ps kept ih =>
    obtain ⟨tags,cost⟩ := ih ord (List.pairwise_cons.mp up).2
    simp only [labelView,kept,↓reduceIte,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,
      TimeM.time_pure,List.length_cons]
    exact ⟨.cons (first_names ord (lt_of_not_ge kept)) tags,by simp only [List.length_cons] at cost;omega⟩
  | case4 src p ps short ih =>
    obtain ⟨tags,cost⟩ := ih ord (List.pairwise_cons.mp up).2
    have atEnd : NamesAt src p none := by
      intro u v s col
      obtain ⟨pre,tail,rfl,h⟩ := s
      cases tail with
      | nil => change u=v at h; exact (col.2.not_ge (h ▸ col.1)).elim
      | cons c t =>
        cases pre with
        | nil => exact (short u c t rfl).elim
        | cons k pre =>
          cases rest : pre++u::c::t with
          | nil => simp at rest
          | cons j more => exact (short k j more (by simp [rest])).elim
    have emit : (labelView src (p::ps)).ret=none::(labelView src ps).ret ∧
        (labelView src (p::ps)).time=4+(labelView src ps).time := by
      cases src with
      | nil => simp [labelView]
      | cons u rest =>
        cases rest with
        | nil => simp [labelView]
        | cons v t => exact (short u v t rfl).elim
    rw [emit.1,emit.2,List.length_cons]
    exact ⟨.cons atEnd tags,by omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
