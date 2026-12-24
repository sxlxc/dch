module

public import DCH.Merger.BaseReport
import Mathlib.Tactic

/-! Local neighbor identities at a splice in a sorted upper chain. -/

@[expose] public section

namespace DCH.Merger

structure BaseChain (B : Finset Point) (xs : List Point) : Prop where
  increasing : xs.Pairwise (fun p q => p.1 < q.1)
  vertices : ∀ q, q ∈ xs ↔ q ∈ upperVertices B
  inputs : ∀ q, q ∈ xs ↔ q ∈ B

def links (before : List Point) (p : Point) (after : List Point) : Neighbors :=
  ⟨before.getLast?,p,after.head?⟩

private theorem next_edge_of_cut {B : Finset Point} {pre tail : List Point} {p q : Point}
    (h : BaseChain B (pre ++ p::q::tail)) : Adjacent (upperVertices B) p q := by
  have ⟨_,ht,hpre⟩ := List.pairwise_append.mp h.increasing
  have ⟨hp,hqs⟩ := List.pairwise_cons.mp ht
  have hq := (List.pairwise_cons.mp hqs).1
  refine ⟨(h.vertices p).mp (by simp),(h.vertices q).mp (by simp),hp _ (by simp),?_⟩
  intro x hx hpx
  have hm := (h.vertices x).mpr hx
  rcases List.mem_append.mp hm with h₁ | h₂
  · exact ((hpre _ h₁ p (by simp)).asymm hpx).elim
  · rcases List.mem_cons.mp h₂ with rfl | h₂
    · exact (lt_irrefl _ hpx).elim
    · rcases List.mem_cons.mp h₂ with rfl | h₂
      · exact le_rfl
      · exact (hq _ h₂).le

theorem links_valid {B : Finset Point} {pre post : List Point} {p : Point}
    (h : BaseChain B (pre ++ p::post)) : (links pre p post).Valid B := by
  refine ⟨(h.vertices _).mp (by simp [links]),?_,?_⟩
  · cases hl : pre.getLast? with
    | none =>
      have he := List.getLast?_eq_none_iff.mp hl
      subst pre
      simp only [links,List.getLast?_nil]
      intro q hq
      rcases List.mem_cons.mp ((h.vertices q).mpr hq) with rfl | hq
      · rfl
      · exact ((List.pairwise_cons.mp h.increasing).1 q hq).le
    | some l =>
      obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp hl
      simp only [links,hl]
      apply next_edge_of_cut (pre := ys) (tail := post)
      simpa using h
  · cases hr : post.head? with
    | none =>
      have he := List.head?_eq_none_iff.mp hr
      subst post
      simp only [links,List.head?_nil]
      intro q hq
      rcases List.mem_append.mp ((h.vertices q).mpr hq) with hp | hq
      · exact ((List.pairwise_append.mp h.increasing).2.2 q hp p (by simp)).le
      · have he := List.mem_singleton.mp hq; rw [he]
    | some r =>
      obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp hr
      exact next_edge_of_cut h

def markRun (prior : Option Point) (next : Option Point) :
    List (Point × Bool) → List Candidate
  | [] => []
  | (p,flag)::tail =>
    let right := (tail.head?.map Prod.fst).or next
    ⟨⟨prior,p,right⟩,flag⟩ :: markRun (some p) next tail

@[simp] theorem markRun_points (before after : Option Point) (W : List (Point × Bool)) :
    (markRun before after W).map (fun n => n.neighbors.point) = W.map Prod.fst := by
  induction W generalizing before with
  | nil => rfl
  | cons x tail ih => cases x; simp [markRun,ih]

@[simp] theorem markRun_length (before after : Option Point) (W : List (Point × Bool)) :
    (markRun before after W).length = W.length := by
  simpa only [List.length_map] using congrArg List.length (markRun_points before after W)

theorem markRun_at_cut (pre post : List Point) {W : List (Point × Bool)} {n : Candidate}
    (hn : n ∈ markRun pre.getLast? post.head? W) :
    ∃ l p f r, W = l ++ (p,f)::r ∧
      n = ⟨links (pre ++ l.map Prod.fst) p (r.map Prod.fst ++ post), f⟩ := by
  induction W generalizing pre with
  | nil => simp [markRun] at hn
  | cons x tail ih =>
    obtain ⟨p,f⟩ := x
    simp only [markRun,List.mem_cons] at hn
    obtain rfl | hn := hn
    · exact ⟨[],p,f,tail,rfl,by simp [links]⟩
    · have hprev : (pre ++ [p]).getLast? = some p := by simp
      rw [← hprev] at hn
      obtain ⟨l,q,g,r,he,hN⟩ := ih _ hn
      exact ⟨(p,f)::l,q,g,r,by rw [he]; rfl,by simpa [List.append_assoc] using hN⟩

/-- Local splice with a potentially empty fresh interval. The optional end
records are exactly the predecessor and successor of the removed input.
The untouched prefix and suffix are used only in the semantic proof. -/
structure SpliceView where
  prefixPart : List Point
  leftEnd : Option Point
  old : Point
  fresh : List Point
  rightEnd : Option Point
  suffixPart : List Point

def SpliceView.oldList (v : SpliceView) :=
  v.prefixPart ++ v.leftEnd.toList ++ [v.old] ++ v.rightEnd.toList ++ v.suffixPart

def SpliceView.newList (v : SpliceView) :=
  v.prefixPart ++ v.leftEnd.toList ++ v.fresh ++ v.rightEnd.toList ++ v.suffixPart

def SpliceView.window (v : SpliceView) (leftVisible rightVisible : Bool) :=
  v.leftEnd.toList.map (fun p => (p,leftVisible)) ++ v.fresh.map (fun p => (p,false))
     ++ v.rightEnd.toList.map (fun p => (p,rightVisible))

@[simp] theorem SpliceView.map_window (v : SpliceView) (L R : Bool) :
    (v.window L R).map Prod.fst = v.leftEnd.toList ++ v.fresh ++ v.rightEnd.toList := by
  simp [SpliceView.window, List.map_map, Function.comp_def]

structure SpliceView.Valid (v : SpliceView) (B B' : Finset Point) : Prop where
  before : BaseChain B v.oldList
  after : BaseChain B' v.newList
  left : v.leftEnd = none → v.prefixPart = []
  right : v.rightEnd = none → v.suffixPart = []
  freshInputs : ∀ q ∈ v.fresh, q ∉ B

theorem SpliceView.Valid.unchanged {v : SpliceView} {B B' : Finset Point} (h : v.Valid B B')
    {q : Point} (hq : q ∈ B') (hn : q ∉ v.leftEnd.toList ++ v.fresh ++ v.rightEnd.toList) :
    ∃ N : Neighbors, N.point = q ∧ N.Valid B ∧ N.Valid B' := by
  have hm := (h.after.inputs q).mpr hq
  change q ∈ _ ++ _ at hm
  have hc : q ∈ v.prefixPart ∨ q ∈ v.suffixPart := by
    simp only [List.mem_append] at hm
    simp only [List.mem_append,not_or] at hn
    tauto
  rcases hc with hpre | hpost
  · obtain ⟨as,bs,he⟩ := List.append_of_mem hpre
    cases heL : v.leftEnd with
    | none => simp [h.left heL] at hpre
    | some l =>
      let N := links as q (bs ++ [l])
      refine ⟨N,rfl,?_,?_⟩
      · have hc' : BaseChain B (as ++ q::(bs ++ l::v.old::(v.rightEnd.toList ++ v.suffixPart))) := by
          simpa [oldList,heL,he,List.append_assoc] using h.before
        simpa [N,links,List.head?_append] using links_valid hc'
      · have hc' : BaseChain B' (as ++ q::(bs ++ l::(v.fresh ++ v.rightEnd.toList ++ v.suffixPart))) := by
          simpa [newList,heL,he,List.append_assoc] using h.after
        simpa [N,links,List.head?_append] using links_valid hc'
  · obtain ⟨as,bs,he⟩ := List.append_of_mem hpost
    cases heR : v.rightEnd with
    | none => simp [h.right heR] at hpost
    | some r =>
      let N := links (r::as) q bs
      refine ⟨N,rfl,?_,?_⟩
      · have hc' : BaseChain B (((v.prefixPart ++ v.leftEnd.toList ++ [v.old]) ++ (r::as)) ++ q::bs) := by
          simpa [oldList,heR,he,List.append_assoc] using h.before
        have eqL : (((v.prefixPart ++ v.leftEnd.toList ++ [v.old]) ++ r::as)).getLast? =
            (r::as).getLast? := List.getLast?_append_of_ne_nil _ (by simp)
        simpa only [N,links,eqL] using links_valid hc'
      · have hc' : BaseChain B' (((v.prefixPart ++ v.leftEnd.toList ++ v.fresh) ++ (r::as)) ++ q::bs) := by
          simpa [newList,heR,he,List.append_assoc] using h.after
        have eqL : (((v.prefixPart ++ v.leftEnd.toList ++ v.fresh) ++ r::as)).getLast? =
            (r::as).getLast? := List.getLast?_append_of_ne_nil _ (by simp)
        simpa only [N,links,eqL] using links_valid hc'

theorem SpliceView.Valid.candidates {v : SpliceView} {B B' : Finset Point} (h : v.Valid B B')
    (c : Point) (disjoint : c ∉ B') (L R : Bool)
    (hl : ∀ p ∈ v.leftEnd, L = true ↔ p ∈ upperVertices (insert c B : Finset Point))
    (hr : ∀ p ∈ v.rightEnd, R = true ↔ p ∈ upperVertices (insert c B : Finset Point)) :
    let C := markRun v.prefixPart.getLast? v.suffixPart.head? (v.window L R)
    CandidateRun B B' c C := by
  let W := v.window L R
  let C := markRun v.prefixPart.getLast? v.suffixPart.head? W
  have hpoints : C.map (fun n => n.neighbors.point) = W.map Prod.fst := markRun_points ..
  have he : v.newList = v.prefixPart ++ W.map Prod.fst ++ v.suffixPart := by
    simp [SpliceView.newList,W,List.append_assoc]
  refine ⟨?_,?_,?_⟩
  · apply (List.pairwise_map (l := C) (f := fun n => n.neighbors.point) (R := fun p q => p.1 < q.1)).mp
    rw [hpoints]
    have hsort := h.after.increasing
    rw [he] at hsort
    exact (List.pairwise_append.mp (List.pairwise_append.mp hsort).1).2.1
  · intro n hn
    obtain ⟨l,p,f,r,hw,rfl⟩ := markRun_at_cut v.prefixPart v.suffixPart hn
    have hv := h.after
    change W = _ at hw
    rw [he,hw] at hv
    refine ⟨links_valid (by simpa [List.append_assoc] using hv),?_⟩
    have hm : (p,f) ∈ W := by rw [hw]; simp
    change _ ∈ v.window L R at hm
    simp only [SpliceView.window,List.mem_append,List.mem_map] at hm
    change f = true ↔ p ∈ upperVertices (insert c B : Finset Point)
    rcases hm with ((⟨q,hq,heq⟩ | ⟨q,hq,heq⟩) | ⟨q,hq,heq⟩)
    · cases heq
      exact hl _ (by simpa using hq)
    · cases heq
      simp only [Bool.false_eq_true,false_iff]
      intro hv'
      have hinput := upperVertices_subset _ hv'
      rcases Finset.mem_insert.mp hinput with hqc | hBq
      · apply disjoint
        rw [← hqc]
        exact (h.after.inputs p).mp (by simp [SpliceView.newList,hq])
      · exact h.freshInputs p hq hBq
    · cases heq
      exact hr _ (by simpa using hq)
  · intro q hq hn
    apply h.unchanged hq
    simpa only [markRun_points,SpliceView.map_window] using hn

/-- Actual output routine at a base splice. The only arguments outside the
changed window are the preceding and following record links. -/
noncomputable def spliceReport (c : Point) (outerLeft outerRight : Option Point)
    (W : List (Point × Bool)) (was isNow : Bool) :=
  baseReport c was isNow (markRun outerLeft outerRight W)

/-- Correctness and output-sensitive work for the entire classification of a
base-side splice. Only its predecessor, successor and fresh inputs are inspected.
The old and new singleton visibility bits come from maintained brackets. -/
theorem base_splice_report {v : SpliceView} {B B' : Finset Point} (h : v.Valid B B')
    (c : Point) (hB : c ∉ B) (hB' : c ∉ B') (L R : Bool)
    (hl : ∀ p ∈ v.leftEnd, L = true ↔ p ∈ upperVertices (insert c B : Finset Point))
    (hr : ∀ p ∈ v.rightEnd, R = true ↔ p ∈ upperVertices (insert c B : Finset Point))
    (old new : Bracket) (ho : old.Valid B c) (hn : new.Valid B' c) :
    let W := v.window L R
    let res := spliceReport c v.prefixPart.getLast? v.suffixPart.head? W (old.above c) (new.above c)
    res.1 = (UpperChain (insert c B')).filter (fun p => decide (p ∉ UpperChain (insert c B))) ∧
    res.2 + W.length ≤ 3*v.fresh.length + 8 := by
  obtain ⟨he,ht⟩ := baseReport_correct hB hB' (h.candidates c hB' L R hl hr)
    (singleton_visible_iff hB ho).symm (singleton_visible_iff hB' hn).symm
  refine ⟨he,?_⟩
  rw [markRun_length] at ht
  have hw : (v.window L R).length ≤ v.fresh.length + 2 := by
    cases hl : v.leftEnd <;> cases hr : v.rightEnd <;> simp [SpliceView.window,hl,hr]
  unfold spliceReport
  omega

end DCH.Merger
