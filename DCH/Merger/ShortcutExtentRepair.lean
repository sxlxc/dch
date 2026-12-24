module

public import DCH.Merger.ShortcutIndex
import Mathlib.Tactic

/-! Moving cutting columns for an old shortcut. Intersect its line with
each edge in the replacement window and with the unchanged parts of its
old extent. No edge outside the window is traversed. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.ShortcutExtentRepair
open Set Overlay SpliceView
open scoped Classical

abbrev Range := ℝ×ℝ
def contains (j : Range) (x : ℝ) := x∈Icc j.1 j.2

def onEdge (k : Shortcut) (e : Edge) : Range :=
  let m := edgeSlope e.l e.r-edgeSlope k.left k.right
  let b := (k.left.2-edgeSlope k.left k.right*k.left.1)-e.intercept
  if 0<m then (max e.l.1 (b/m),e.r.1)
  else if m<0 then (e.l.1,min e.r.1 (b/m))
  else if b≤0 then (e.l.1,e.r.1) else (1,0)

theorem edge_spec (k : Shortcut) (e : Edge) (x : ℝ) : contains (onEdge k e) x ↔
    x∈Icc e.l.1 e.r.1 ∧ k.height x≤edgeHeight e.l e.r x := by
  let m := edgeSlope e.l e.r-edgeSlope k.left k.right
  let b := (k.left.2-edgeSlope k.left k.right*k.left.1)-e.intercept
  have eq : k.height x≤edgeHeight e.l e.r x ↔ b≤x*m := by
    dsimp [m,b,Shortcut.height,edgeHeight,Edge.intercept];constructor <;> intro h <;> linarith only [h]
  rw [eq]
  change contains (if 0<m then (max e.l.1 (b/m),e.r.1) else if m<0 then (e.l.1,min e.r.1 (b/m)) else if b≤0 then (e.l.1,e.r.1) else (1,0)) x ↔ _
  rcases lt_trichotomy m 0 with neg|zero|pos
  · simp only [not_lt.mpr neg.le,neg,ite_false,ite_true,contains,mem_Icc,le_min_iff,le_div_iff_of_neg neg];tauto
  · simp only [zero,lt_irrefl,ite_false,mul_zero];by_cases ok : b≤0
    · simp [ok,contains]
    · simp [ok,contains,mem_Icc]
  · simp only [pos,ite_true,contains,mem_Icc,max_le_iff,div_le_iff₀ pos];tauto

def leftover (v : SpliceView) (g : CutGuard) : List Range :=
  (v.leftEnd.map (fun p => (g.lo,min g.hi p.1))).toList ++ (v.rightEnd.map (fun p => (max g.lo p.1,g.hi))).toList

def intervals (v : SpliceView) (g : CutGuard) : List Range := leftover v g++(edges v.patch).map (onEdge g.cut)

private theorem at_anchor {T U : Finset Point} {v : SpliceView} (e : v.Valid T U) {p : Point} {x : ℝ}
    (anchor : v.leftEnd=some p ∨ v.rightEnd=some p) :
    (p.1,x)∈upperClosure T ↔ (p.1,x)∈upperClosure U := by
  have ov := (e.before.vertices p).mp (by rcases anchor with h|h <;> simp [oldList,h])
  have nv := (e.after.vertices p).mp (by rcases anchor with h|h <;> simp [newList,h])
  have iff_ {F : Finset Point} (vert : p∈upperVertices F) : (p.1,x)∈upperClosure F ↔ x≤p.2 := by
    refine ⟨fun mem => upperVertex_top vert mem,fun low => ?_⟩
    obtain ⟨y,hy,h⟩ := vert.1;exact ⟨y,low.trans hy,h⟩
  rw [iff_ ov,iff_ nv]

theorem local_span {T U : Finset Point} {v : SpliceView} (edit : v.Valid T U) {x : ℝ}
    (inside : Spans (UpperChain U) x) (within : ¬v.Outside x) : Spans v.patch x := by
  have nearL (p : Point) (eq : v.leftEnd=some p) : p.1≤x := le_of_not_gt (fun lt => within (.inl ⟨p,eq,lt⟩))
  have nearR (p : Point) (eq : v.rightEnd=some p) : x≤p.1 := le_of_not_gt (fun lt => within (.inr ⟨p,eq,lt⟩))
  rw [edit.new_patch] at inside
  have ord := upperChain_increasing U;rw [edit.new_patch] at ord
  have split := List.pairwise_append.mp ord
  obtain ⟨⟨p,hp,le⟩,q,hq,ge⟩ := inside
  constructor
  · cases eq : v.leftEnd with
    | some l => exact ⟨l,by simp [patch,eq],nearL _ eq⟩
    | none =>
      rcases List.mem_append.mp hp with first|tail
      · rcases List.mem_append.mp first with h|h
        · simp [edit.left eq] at h
        · exact ⟨p,h,le⟩
      · cases er : v.rightEnd with
        | none => simp [edit.right er] at tail
        | some r =>
          have rt : r∈v.patch := by simp [patch,er]
          exact ⟨r,rt,((split.2.2 _ (List.mem_append_right _ rt) _ tail).le.trans le)⟩
  · cases er : v.rightEnd with
    | some r => exact ⟨r,by simp [patch,er],nearR _ er⟩
    | none =>
      rcases List.mem_append.mp hq with first|tail
      · rcases List.mem_append.mp first with h|h
        · cases el : v.leftEnd with
          | none => simp [edit.left el] at h
          | some l =>
            have lt : l∈v.patch := by simp [patch,el]
            exact ⟨l,lt,ge.trans ((List.pairwise_append.mp split.1).2.2 _ h _ lt).le⟩
        · exact ⟨q,h,ge⟩
      · simp [edit.right er] at tail

theorem intervals_spec {T U : Finset Point} {v : SpliceView} (edit : v.Valid T U) (g : CutGuard)
    (old : g.cut.extent (upperClosure T)=Icc g.lo g.hi) (x : ℝ) :
    x∈g.cut.extent (upperClosure U) ↔ ∃j∈intervals v g, contains j x := by
  let z : Point := (x,g.cut.height x)
  have region (F : Finset Point) : x∈g.cut.extent (upperClosure F) ↔ z∈upperClosure F := Iff.rfl
  have sorted : v.patch.Pairwise (fun p q => p.1<q.1) := (window_canonical edit.new_patch) ▸ upperChain_increasing _
  have left (l : Point) (at_ : v.leftEnd=some l) (le : x≤l.1) :
      x∈g.cut.extent (upperClosure T) ↔ x∈g.cut.extent (upperClosure U) := by
    rcases le.lt_or_eq with lt|rfl
    · exact edit.outside_closure (p:=z) (.inl ⟨l,at_,lt⟩)
    · exact at_anchor edit (.inl at_)
  have right (r : Point) (at_ : v.rightEnd=some r) (le : r.1≤x) :
      x∈g.cut.extent (upperClosure T) ↔ x∈g.cut.extent (upperClosure U) := by
    rcases le.lt_or_eq with lt|rfl
    · exact edit.outside_closure (p:=z) (.inr ⟨r,at_,lt⟩)
    · exact at_anchor edit (.inr at_)
  have whole (span : Spans v.patch x) : Spans (UpperChain U) x := by
    rw [edit.new_patch];obtain ⟨⟨p,hp,le⟩,q,hq,ge⟩ := span
    exact ⟨⟨p,List.mem_append_left _ (List.mem_append_right _ hp),le⟩,q,List.mem_append_left _ (List.mem_append_right _ hq),ge⟩
  constructor
  · intro hit
    by_cases ext_ : v.Outside x
    · rcases ext_ with ⟨l,at_,lt⟩|⟨r,at_,lt⟩
      · have prev : x∈Icc g.lo g.hi := old ▸ (left l at_ lt.le).mpr hit
        refine ⟨(g.lo,min g.hi l.1),List.mem_append_left _ (List.mem_append_left _ ?_),prev.1,le_min prev.2 lt.le⟩
        simp [show v.leftEnd=some l from at_]
      · have prev : x∈Icc g.lo g.hi := old ▸ (right r at_ lt.le).mpr hit
        refine ⟨(max g.lo r.1,g.hi),List.mem_append_left _ (List.mem_append_right _ ?_),max_le prev.1 lt.le,prev.2⟩
        simp [show v.rightEnd=some r from at_]
    · have ⟨span,high⟩ := closure_iff_roof.mp ((region U).mp hit)
      have patch := local_span edit span ext_
      obtain ⟨e,mem,on⟩ := (graph_roof sorted (x,roof v.patch x)).mpr ⟨patch,rfl⟩
      exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem mem),(edge_spec g.cut e x).mpr ⟨on.1,high.trans_eq ((window_height edit.new_patch patch).symm.trans on.2)⟩⟩
  · rintro ⟨j,mem,cover⟩
    rcases List.mem_append.mp mem with end_|edge
    · rcases List.mem_append.mp end_ with l|r
      · obtain ⟨p,at_,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp l)
        exact (left _ at_ (le_min_iff.mp cover.2).2).mp (old ▸ And.intro cover.1 (le_min_iff.mp cover.2).1)
      · obtain ⟨p,at_,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp r)
        exact (right _ at_ (max_le_iff.mp cover.1).2).mp (old ▸ And.intro (max_le_iff.mp cover.1).1 cover.2)
    · obtain ⟨e,em,rfl⟩ := List.mem_map.mp edge
      obtain ⟨r,low⟩ := (edge_spec _ _ _).mp cover
      obtain ⟨span,he⟩ := (graph_roof sorted (x,edgeHeight e.l e.r x)).mp ⟨e,em,r,rfl⟩
      exact closure_iff_roof.mpr ⟨whole span,low.trans_eq (he.trans (window_height edit.new_patch span))⟩

private theorem loss_in_edit {T U : Finset Point} {v : SpliceView} (edit : v.Valid T U) (k : Shortcut) {x : ℝ}
    (hit : x∈k.extent (upperClosure T)) (lost : x∉k.extent (upperClosure U)) : v.InEdit x := by
  let z : Point := (x,k.height x)
  constructor
  · intro l eq;by_contra! le
    rcases le.lt_or_eq with lt|rfl
    · exact lost ((edit.outside_closure (p:=z) (.inl ⟨l,eq,lt⟩)).mp hit)
    · exact lost ((at_anchor edit (.inl eq)).mp hit)
  · intro r eq;by_contra! le
    rcases le.lt_or_eq with lt|rfl
    · exact lost ((edit.outside_closure (p:=z) (.inr ⟨r,eq,lt⟩)).mp hit)
    · exact lost ((at_anchor edit (.inr eq)).mp hit)

/-- A cut whose extent shrinks meets one of the three original vertex columns. -/
theorem touches_of_loss {T U : Finset Point} {v : SpliceView} (edit : v.Valid T U) (k : Shortcut) {x : ℝ}
    (hit : x∈k.extent (upperClosure T)) (lost : x∉k.extent (upperClosure U)) :
    ∃a∈v.anchors,a∈k.extent (upperClosure T) := by
  let z : Point := (x,k.height x)
  have within := loss_in_edit edit k hit lost
  have old_mem : v.old.1∈v.anchors := by simp [anchors]
  cases edit.incident_column (p:=z) hit within with
  | left l eq span _ =>
    rcases cut_at_one_endpoint (edit.old_left_link eq) span hit with left|old
    · exact ⟨l.1,by simp [anchors,eq],left⟩
    · exact ⟨v.old.1,old_mem,old⟩
  | right r eq span _ =>
    rcases cut_at_one_endpoint (edit.old_right_link eq) span hit with old|right
    · exact ⟨v.old.1,old_mem,old⟩
    · exact ⟨r.1,by simp [anchors,eq],right⟩
  | vertical _ eq => exact ⟨_,old_mem,eq ▸ hit⟩

theorem untouched {T U : Finset Point} {v : SpliceView} (edit : v.Valid T U)
    (shrink : upperClosure U⊆upperClosure T) (k : Shortcut)
    (away : ∀a∈v.anchors,a∉k.extent (upperClosure T)) :
    k.extent (upperClosure U)=k.extent (upperClosure T) := by
  apply Set.Subset.antisymm
  · intro x hit;exact shrink hit
  intro x hit;by_contra lost
  obtain ⟨a,at_,mem⟩ := touches_of_loss edit k hit lost
  exact away _ at_ mem

open Filter
open scoped Topology

/-- The strict owner stored on an original vertex suffices even when the lost
column lies exactly on the old roof. Perturb towards an effective witness
inside the open edit, then use linearity of the incident old edge. -/
theorem candidate_of_loss {T U : Finset Point} {v : SpliceView} {H : Finset Shortcut}
    (a : AnchorOwners v) (stored : a.Correct H) (edit : v.Valid T U)
    (k : Shortcut) (member : k∈H) (eff : k.effective T) {x : ℝ}
    (hit : x∈k.extent (upperClosure T)) (lost : x∉k.extent (upperClosure U)) : k∈a.candidates := by
  obtain ⟨q,hq,high⟩ := eff
  let z : Point := (x,k.height x)
  let f (t : ℝ) := (1-t)*x+t*q.1
  have inside := loss_in_edit edit k hit lost
  have cont : Continuous f := by dsimp [f];fun_prop
  have tends := (cont.tendsto' 0 x (by simp [f])).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have left : ∀ᶠ t in 𝓝[>] (0:ℝ),∀l∈v.leftEnd,l.1<f t := by
    cases eq : v.leftEnd with
    | none => simp
    | some l => simpa using tends.eventually (isOpen_Ioi.eventually_mem (inside.1 l eq))
  have right : ∀ᶠ t in 𝓝[>] (0:ℝ),∀r∈v.rightEnd,f t<r.1 := by
    cases eq : v.rightEnd with
    | none => simp
    | some r => simpa using tends.eventually (isOpen_Iio.eventually_mem (inside.2 r eq))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,lt,rt,rng⟩ := (left.and (right.and pos)).exists
  let w : Point := (1-t) • z+t • q
  have mem : w∈upperClosure T := (convex_upperClosure _) hit hq.1 (sub_nonneg.mpr rng.2.le) rng.1.le (by ring)
  have above : k.height w.1<w.2 := by
    change k.height ((1-t)*x+t*q.1)<(1-t)*k.height x+t*q.2
    have good := mul_lt_mul_of_pos_left high rng.1
    dsimp only [Shortcut.height] at good ⊢
    linarith only [good]
  have cen : k.height v.old.1<v.old.2 → k∈a.candidates := fun h =>
    List.mem_append_left _ (List.mem_append_right _ (Option.mem_toList.mpr ((stored.2.1 k).mpr ⟨member,h⟩)))
  cases edit.incident_column mem ⟨lt,rt⟩ with
  | left l eq span _ =>
    rcases cut_above_endpoint (edit.old_left_link eq) span mem k above with h|h
    · have own := (stored.1 k).mpr;rw [eq] at own
      exact List.mem_append_left _ (List.mem_append_left _ (Option.mem_toList.mpr (own ⟨member,h⟩)))
    · exact cen h
  | right r eq span _ =>
    rcases cut_above_endpoint (edit.old_right_link eq) span mem k above with h|h
    · exact cen h
    · have own := (stored.2.2 k).mpr;rw [eq] at own
      exact List.mem_append_right _ (Option.mem_toList.mpr (own ⟨member,h⟩))
  | vertical _ col =>
    have atOld : (v.old.1,w.2)∈upperClosure T := by simpa [←col] using mem
    exact cen (col ▸ above.trans_le (upperVertex_top edit.old_vertex atOld))

def cover (a b : Range) : Range := (min a.1 b.1,max a.2 b.2)

def envelope : List Range → Option Range
  | [] => none
  | j::tail =>
    let rest := envelope tail
    if j.1≤j.2 then some ((rest.map (cover j)).getD j) else rest

def unionOf (L : List Range) : Set ℝ := {x | ∃j∈L,contains j x}

private theorem envelope_spec (L : List Range) :
    match envelope L with
    | none => unionOf L=∅
    | some j => j.1∈unionOf L ∧ j.2∈unionOf L ∧ unionOf L⊆Icc j.1 j.2 := by
  induction L with
  | nil => simp [envelope,unionOf]
  | cons j tail ih =>
    have union : unionOf (j::tail)=Icc j.1 j.2∪unionOf tail := by
      ext x;simp [unionOf,contains]
    rw [envelope,union];by_cases ok : j.1≤j.2
    · simp only [ok,ite_true]
      cases eq : envelope tail with
      | none => rw [eq] at ih;simp [ih,ok]
      | some t =>
        rw [eq] at ih
        change min j.1 t.1∈Icc j.1 j.2∪unionOf tail ∧ max j.2 t.2∈Icc j.1 j.2∪unionOf tail ∧ Icc j.1 j.2∪unionOf tail⊆Icc (min j.1 t.1) (max j.2 t.2)
        refine ⟨?_,?_,?_⟩
        · rcases le_total j.1 t.1 with pos|neg
          · rw [min_eq_left pos];exact .inl ⟨le_rfl,ok⟩
          · rw [min_eq_right neg];exact .inr ih.1
        · rcases le_total j.2 t.2 with pos|neg
          · rw [max_eq_right pos];exact .inr ih.2.1
          · rw [max_eq_left neg];exact .inl ⟨ok,le_rfl⟩
        · rintro x (hit|hit)
          · exact ⟨(min_le_left ..).trans hit.1,hit.2.trans (le_max_left ..)⟩
          · exact ⟨(min_le_right ..).trans (ih.2.2 hit).1,(ih.2.2 hit).2.trans (le_max_right ..)⟩
    · simp only [ok,ite_false,Icc_eq_empty ok,empty_union];exact ih

def refresh (v : SpliceView) (g : CutGuard) : Option CutGuard :=
  (envelope (intervals v g)).bind fun j => if ok : j.1≤j.2 then some ⟨g.cut,j.1,j.2,ok⟩ else none

theorem refresh_correct {T U : Finset Point} {v : SpliceView} (edit : v.Valid T U) (g : CutGuard)
    (old : g.cut.extent (upperClosure T)=Icc g.lo g.hi) :
    match refresh v g with
    | none => g.cut.extent (upperClosure U)=∅
    | some fresh => fresh.cut=g.cut ∧ fresh.cut.extent (upperClosure U)=Icc fresh.lo fresh.hi := by
  have same : unionOf (intervals v g)=g.cut.extent (upperClosure U) := by ext x;exact (intervals_spec edit g old x).symm
  have found := envelope_spec (intervals v g)
  cases eq : envelope (intervals v g) with
  | none =>
    rw [eq] at found
    simpa [refresh,eq] using same.symm.trans found
  | some j =>
    rw [eq] at found;rw [same] at found
    have width : j.1≤j.2 := (found.2.2 found.1).2
    simp only [refresh,eq,Option.bind_some,width,dite_eq_left,true_and]
    exact found.2.2.antisymm ((MarkerGap.extent_ord g.cut).out found.1 found.2.1)

theorem refresh_live {T U : Finset Point} {v : SpliceView} (edit : v.Valid T U) (g : CutGuard)
    (old : g.cut.extent (upperClosure T)=Icc g.lo g.hi) (effective : g.cut.effective U) :
    ∃ n,refresh v g=some n ∧ n.cut=g.cut ∧ n.cut.extent (upperClosure U)=Icc n.lo n.hi := by
  have proof := refresh_correct edit g old
  cases eq : refresh v g with
  | none =>
    rw [eq] at proof;obtain ⟨p,vert,hi⟩ := effective
    obtain ⟨y,hy,mem⟩ := vert.1
    have has : p.1∈g.cut.extent (upperClosure U) := ⟨y,hi.le.trans hy,mem⟩
    rw [proof] at has;exact has.elim
  | some n => rw [eq] at proof;exact ⟨n,rfl,proof⟩

theorem range_count (v : SpliceView) (g : CutGuard) : (intervals v g).length≤v.fresh.length+4 := by
  have small : (leftover v g).length≤2 := by cases l : v.leftEnd <;> cases r : v.rightEnd <;> simp [leftover,l,r]
  simp only [intervals,List.length_append,List.length_map,edges_length]
  have := v.patch_length;omega

end DCH.Merger.ShortcutExtentRepair
