module

public import DCH.Merger.ReestablishInward
public import DCH.Merger.StablePartner

/-! Line 16 of Replace uses at most two incidences of each reversed streak.
Its end records already name their facing source edges. Only the first
and last source vertices strictly inside the streak can have an adjacent
exposed pivot across its boundary. A streak within a single source edge
therefore contributes no entry. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.LostEquality
open Set Overlay Historical GuardIndex
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "E" => EdgeEquality S V G
local notation "End" => SiteEnd S V G
local notation "Prior" => discretize V G

/-- An equality on a virtual ray has no facing open edge of the edited source. -/
def Facing (e : E) (pair : Option (Point × Point)) : Prop :=
  match pair with
  | none => ¬InnerSpan (UpperChain V) e.point.1
  | some (l,r) => Adjacent (upperVertices V) l r ∧ e.point.1∈Ioo l.1 r.1

/-- Both entries are keyed by the *outside pivot* and the direction of
its neighbor. Each address names an equality record in the old archive. -/
structure Entry (α : Type) where
  pivot : Point
  right : Bool
  contact : α

def writeLeft (lo hi : E) (edge : Option (Point × Point)) : List (Entry E) :=
  match edge with
  | none => []
  | some (l,r) => if r.1<hi.point.1 then [⟨l,true,lo⟩] else []

def writeRight (lo hi : E) (edge : Option (Point × Point)) : List (Entry E) :=
  match edge with
  | none => []
  | some (l,r) => if lo.point.1<l.1 then [⟨r,false,hi⟩] else []

def boundary (faces : E→Option (Point × Point)) (lo hi : E) :=
  writeLeft lo hi (faces lo) ++ writeRight lo hi (faces hi)

/-- The list is the write log of a sweep of the indicated site fragment.
Its construction reads a cell once and emits at most two assignments. -/
def rows (faces : E→Option (Point × Point)) {a b : End} : Sites table a b → List (Entry E)
  | .done _ => []
  | .step (.forward ..) tail => rows faces tail
  | .step (.reverse e f ..) tail => boundary faces e f ++ rows faces tail

private theorem hit {lo hi : E} (faces : E → Option (Point × Point)) (valid : ∀ e, Facing e (faces e))
    (d : Bool) {z p : Point} (edge : if d then Adjacent (upperVertices V) p z else Adjacent (upperVertices V) z p)
    (inside : z.1 ∈ Ioo lo.point.1 hi.point.1)
    (out : if d then p.1 < lo.point.1 else hi.point.1 < p.1) :
    (⟨p,d,if d then lo else hi⟩ : Entry E)∈boundary faces lo hi := by
  have resolve (e : E) {l r : Point} (adj : Adjacent (upperVertices V) l r) (col : e.point.1∈Ioo l.1 r.1) :
      faces e=some (l,r) := by
    have spec := valid e
    cases h : faces e with
    | none =>
      rw [h] at spec
      exact (spec (inner_between adj.1.1 adj.2.1.1 col)).elim
    | some pair =>
      obtain ⟨u,v⟩ := pair
      rw [h] at spec
      have eq := event_edge_unique upperVertex_x_injective spec.1 adj .finite spec.2 col
      rw [eq]
  cases d with
  | true =>
    have f := resolve lo edge ⟨out,inside.1⟩
    exact List.mem_append_left _ (by simp [writeLeft,f,inside.2])
  | false =>
    have f := resolve hi edge ⟨inside.2,out⟩
    exact List.mem_append_right _ (by simp [writeRight,f,inside.1])

private theorem ordered_entry (faces : E→Option (Point × Point)) (valid : ∀ e,Facing e (faces e))
    {lo hi : E} {z p : Point} {d : Bool} {e : E}
    (m : (⟨p,d,e⟩ : Entry E)∈boundary faces lo hi)
    (edge : if d then Adjacent (upperVertices V) p z else Adjacent (upperVertices V) z p) :
    z.1∈Ioo lo.point.1 hi.point.1 ∧ (if d then e=lo else e=hi) := by
  rcases List.mem_append.mp m with fst | snd
  · cases h : faces lo with
    | none => simp [writeLeft,h] at fst
    | some pair =>
      obtain ⟨a,b⟩ := pair
      simp only [writeLeft,h] at fst
      split at fst
      next less =>
        obtain ⟨rfl,rfl,rfl⟩ := Entry.mk.inj (List.mem_singleton.mp fst)
        have support := valid e
        rw [h] at support
        have same : b=z := by
          apply upperVertex_x_injective support.1.2.1 edge.2.1
          exact (edge.2.2.2 _ support.1.2.1 support.1.2.2.1).antisymm' (support.1.2.2.2 z edge.2.1 edge.2.2.1)
        exact ⟨same ▸ ⟨support.2.2,less⟩,rfl⟩
      next => contradiction
  · cases h : faces hi with
    | none => simp [writeRight,h] at snd
    | some pair =>
      obtain ⟨a,b⟩ := pair
      simp only [writeRight,h] at snd
      split at snd
      next less =>
        obtain ⟨rfl,rfl,rfl⟩ := Entry.mk.inj (List.mem_singleton.mp snd)
        have support := valid e
        rw [h] at support
        have same : a=z := by
          by_contra ne
          have diff : (a,p)≠(z,p) := fun eq => ne (Prod.mk.inj eq).1
          rcases edges_ordered upperVertex_x_injective support.1 edge diff with low|high
          · exact edge.2.2.1.not_ge low
          · exact support.1.2.2.1.not_ge high
        exact ⟨same ▸ ⟨less,support.2.1⟩,rfl⟩
      next => contradiction

private theorem clean (q : End) :
    roof (UpperChain S) q.point.1 ≤ roof (UpperChain Prior) q.point.1 :=
  (site_height q).symm.le.trans (closure_iff_roof.mp (endpoint_mem q)).2

theorem span_of_row (faces : E→Option (Point × Point)) (valid : ∀ e,Facing e (faces e))
    {a b : End} (ss : Sites table a b) {p z : Point} {d : Bool} {e : E}
    (mem : (⟨p,d,e⟩ : Entry E)∈rows faces ss)
    (edge : if d then Adjacent (upperVertices V) p z else Adjacent (upperVertices V) z p) :
    ∃ lo hi : E, .equality lo∈a::ss.records ∧ .equality hi∈a::ss.records ∧
      z.1∈Ioo lo.point.1 hi.point.1 ∧ (if d then e=lo else e=hi) ∧
      ∀ x∈Ioo lo.point.1 hi.point.1, roof (UpperChain Prior) x < roof (UpperChain S) x := by
  induction ss with
  | done => contradiction
  | @step a m b c tail ih =>
    have rest (later : (⟨p,d,e⟩ : Entry E)∈rows faces tail) :
        ∃ lo hi : E, .equality lo∈a::(Sites.step c tail).records ∧ .equality hi∈a::(Sites.step c tail).records ∧
          z.1∈Ioo lo.point.1 hi.point.1 ∧ (if d then e=lo else e=hi) ∧
          ∀ x∈Ioo lo.point.1 hi.point.1,roof (UpperChain Prior) x<roof (UpperChain S) x := by
      obtain ⟨lo,hi,ml,mh,h⟩ := ih later
      exact ⟨lo,hi,.tail _ ml,.tail _ mh,h⟩
    cases c with
    | forward => exact rest mem
    | reverse lo hi w sign =>
      rcases List.mem_append.mp mem with here | later
      · have ⟨inside,eq⟩ := ordered_entry faces valid here edge
        exact ⟨lo,hi,.head _,.tail _ (.head _),inside,eq,sign⟩
      · exact rest later

private theorem has_row (faces : E→Option (Point × Point)) (valid : ∀ e,Facing e (faces e))
    {a b : End} (ss : Sites table a b) {p z : Point} {d : Bool}
    (edge : if d then Adjacent (upperVertices V) p z else Adjacent (upperVertices V) z p)
    (range : z.1∈Icc a.point.1 b.point.1)
    (inner : InnerSpan (UpperChain Prior) p.1)
    (pivot : roof (UpperChain S) p.1<roof (UpperChain Prior) p.1)
    (below : roof (UpperChain Prior) z.1<roof (UpperChain S) z.1) :
    ∃ e : E, (⟨p,d,e⟩ : Entry E)∈rows faces ss := by
  have neq (e : E) : e.point.1≠p.1 := by
    intro eq
    have fr := e.facing
    rw [←discretize_exact] at fr
    exact fr.2 (interior_iff_roof.mpr ⟨eq ▸ inner,e.height.trans_lt (eq ▸ pivot)⟩)
  induction ss with
  | done a => exact (below.not_ge ((range.1.antisymm range.2) ▸ clean a)).elim
  | @step a m b c tail ih =>
    by_cases past : m.point.1≤z.1
    · obtain ⟨e,j⟩ := ih ⟨past,range.2⟩
      cases c with
      | forward => exact ⟨e,j⟩
      | reverse => exact ⟨e,List.mem_append_right _ j⟩
    · have before := lt_of_not_ge past
      cases c with
      | forward a m saved sound w => exact (below.not_ge (sound.2 _ ⟨range.1,before.le⟩)).elim
      | reverse lo hi w sign =>
        have inside : z.1∈Ioo lo.point.1 hi.point.1 :=
          ⟨lt_of_le_of_ne range.1 (fun eq => below.not_ge (eq ▸ clean (.equality lo))),before⟩
        have out : if d then p.1<lo.point.1 else hi.point.1<p.1 := by
          cases d
          · exact lt_of_le_of_ne (le_of_not_gt (fun gt => (sign _ ⟨inside.1.trans edge.2.2.1,gt⟩).not_ge pivot.le)) (neq hi)
          · exact lt_of_le_of_ne (le_of_not_gt (fun lt => (sign _ ⟨lt,edge.2.2.1.trans inside.2⟩).not_ge pivot.le)) (neq lo).symm
        exact ⟨_,List.mem_append_left _ (hit faces valid d edge inside out)⟩

/-- Characterizes the write log at a legal exposed pivot. A stored value
names precisely the first inward archived equality, and the slot has no
writer when the neighbor lies outside. -/
theorem rows_spec (faces : E→Option (Point × Point)) (valid : ∀ e,Facing e (faces e))
    {a b : End} (ss : Sites table a b) {p z : Point} (d : Bool)
    (edge : if d then Adjacent (upperVertices V) p z else Adjacent (upperVertices V) z p)
    (range : z.1∈Icc a.point.1 b.point.1) (inner : InnerSpan (UpperChain Prior) p.1)
    (pivot : roof (UpperChain S) p.1<roof (UpperChain Prior) p.1) (e : E) :
    (⟨p,d,e⟩ : Entry E)∈rows faces ss ↔ roof (UpperChain Prior) z.1<roof (UpperChain S) z.1 ∧
      Nearest (!d) ss.certs ss.equalities (.equality e) z.1 := by
  have forward (j : E) (mem : (⟨p,d,j⟩ : Entry E)∈rows faces ss) :
      roof (UpperChain Prior) z.1<roof (UpperChain S) z.1 ∧ Nearest (!d) ss.certs ss.equalities (.equality j) z.1 := by
    obtain ⟨lo,hi,ml,mh,inside,eq,negative⟩ := span_of_row faces valid ss mem edge
    refine ⟨negative _ inside,?_⟩
    cases d with
    | false =>
      obtain rfl : j=hi := eq
      refine ⟨(ss.index _).mpr mh,neg_le_neg inside.2.le,?_⟩
      intro q m le
      apply neg_le_neg
      exact le_of_not_gt (fun bad => reversal_no_marker negative _ _ _ (face_field true m) ⟨inside.1.trans_le (neg_le_neg_iff.mp le),bad⟩)
    | true =>
      obtain rfl : j=lo := eq
      refine ⟨(ss.index _).mpr ml,inside.1.le,?_⟩
      intro q m le
      exact le_of_not_gt (fun bad => reversal_no_marker negative _ _ _ (face_field false m) ⟨bad,lt_of_le_of_lt le inside.2⟩)
  refine ⟨forward e,?_⟩
  rintro ⟨low,nearest⟩
  obtain ⟨j,m⟩ := has_row faces valid ss edge range inner pivot low
  exact equality_unique (forward j m).2 nearest ▸ m

theorem rows_length (faces : E→Option (Point × Point)) {a b : End} (ss : Sites table a b) :
    (rows faces ss).length≤2*ss.records.length := by
  induction ss with
  | done => exact le_rfl
  | @step a b c cell tail ih =>
    cases cell with
    | forward => simp only [rows,Sites.records,List.length_cons]; omega
    | reverse lo hi w neg =>
      have left : (writeLeft lo hi (faces lo)).length≤1 := by
        cases h : faces lo with
        | none => simp [writeLeft]
        | some pair => simp only [writeLeft]; split <;> simp
      have right : (writeRight lo hi (faces hi)).length≤1 := by
        cases h : faces hi with
        | none => simp [writeRight]
        | some pair => simp only [writeRight]; split <;> simp
      simp only [rows,boundary,List.length_append,Sites.records,List.length_cons]; omega

end DCH.Merger.LostEquality
