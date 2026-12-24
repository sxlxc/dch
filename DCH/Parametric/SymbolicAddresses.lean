module

public import DCH.Parametric.SymbolicOrigins
public import DCH.Parametric.TicketReplay

/-! Each address in an emitted symbolic journal belongs to a live line
of the primary before that edit. Successive ticket directories agree on
the ordered journal, including erasure of an invisible line. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean Sentinels.Symbolic.Support
open scoped Classical
variable {K : Set ℕ} {tag tag' : Point→ℕ}

theorem CarryStages.addressed {σ rep h} {vs out : List (View h)} {bs : List (Birth (σ:=σ) rep)} {js : List Promotion}
    (st : CarryStages vs bs js out) (same : ∀ p∈covered vs,tag p=tag' p ∧ tag p∈K) :
    js.map (Promotion.symbolic tag)=js.map (Promotion.symbolic tag') ∧ ∀ a∈js.map (Promotion.symbolic tag),addresses K a := by
  induction st with
  | stop => exact ⟨rfl,by simp⟩
  | @join birth z bs js out old frame fresh live eq selected output rank previous issued tail ih =>
    have all_ := merged_covered old frame fresh eq
    have rest := ih (all_ ▸ same)
    have ids (f : Point→ℕ) : retiredHandles f z=reportHandles f (payloads old) := by
      rw [retiredHandles,previous,List.flatMap_map];exact view_tickets f old
    have keep {r : Payload} (m : r∈payloads old) {a : Arc} (ha : a∈r.arcs) : tag a.point=tag' a.point ∧ tag a.point∈K := by
      obtain ⟨v,hv,hr⟩ := List.mem_flatMap.mp m
      exact same _ (mem_covered.mpr ⟨v,List.mem_append_left _ hv,view_owns_arc v hr ha⟩)
    have eqid : retiredHandles tag z=retiredHandles tag' z := by
      rw [ids,ids];exact handles_congr _ fun _ m _ ma => (keep m ma).1
    refine ⟨by simp only [List.map_cons,Promotion.symbolic,eqid,rest.1],?_⟩
    intro a m;rcases List.mem_cons.mp m with rfl|m
    · intro i hi;rw [ids] at hi
      obtain ⟨_,r,m,a,ha,rfl,_⟩ := mem_reportHandles.mp hi;exact (keep m ha).2
    · exact rest.2 a m

variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {A : Instance H D} {j : ℕ}

theorem Frame.add_addressed (f : Frame hs A j) (p : Point) (big : 256≤j) (room : f.epoch.count+1≤2^(j+1))
    (fresh : p∉f.epoch.lines) (same : ∀ q∈Insert.insert p f.epoch.lines,tag q=tag' q ∧ tag q∈K) :
    let z := (f.add p big room fresh).data
    z.symbolic tag=z.symbolic tag' ∧ ∀ a∈z.symbolic tag,addresses K a := by
  obtain ⟨seed,line,issued,st⟩ := add_stages f p big room fresh
  have cov : covered (seed::f.store.views f.valid)=Insert.insert p f.epoch.lines := by rw [covered_cons,line,frame_covered,Finset.singleton_union]
  have rest := st.addressed (cov.symm ▸ same)
  exact ⟨congrArg (_::·) rest.1,fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ by intro _ h;contradiction) (rest.2 _)⟩

theorem Frame.erase_addressed (f : Frame hs A j) (i : Address) (c : Cell (epochHeight j))
    (lookup : f.epoch.head.directory.cells i=some c) (alive : c.live=true) (big : 256≤j) (mon : Monotone D)
    (same : ∀ q∈f.epoch.lines,tag q=tag' q ∧ tag q∈K) :
    let z := (f.erase i c lookup alive big mon).data
    z.symbolic tag=z.symbolic tag' ∧ ∀ a∈z.symbolic tag,addresses K a := by
  let z := f.erase i c lookup alive big mon
  let old := f.store.view f.valid c.slot
  obtain ⟨rest,pre,_,live,_,window⟩ := erase_stages f i c lookup alive big mon
  have cv (q) (m : q∈old.lines) : q∈f.epoch.lines := by
    rw [←frame_covered f];exact mem_covered.mpr ⟨old,pre.mem_iff.mpr List.mem_cons_self,m⟩
  have named : tag z.data.primary.point=tag' z.data.primary.point ∧ tag z.data.primary.point∈K := z.line ▸ same _ (cv _ live)
  change z.data.symbolic tag=z.data.symbolic tag' ∧ ∀ a∈z.data.symbolic tag,addresses K a
  cases ep : z.data.patch with
  | none => simp only [Removed.symbolic,ep,←named.1,List.mem_singleton];exact ⟨trivial,fun _ h => h ▸ named.2⟩
  | some pat =>
    rw [ep] at window
    obtain ⟨l,r,frame⟩ : ∃ l r,old.payloads=l++patchOld pat++r := by cases window with | visible p l r a b => exact ⟨l,r,a⟩
    have inside {r : Payload} (m : r∈patchOld pat) {a : Arc} (ha : a∈r.arcs) :=
      same _ (cv _ (view_owns_arc old (frame ▸ List.mem_append_left _ (List.mem_append_right _ m)) ha))
    have ids (f : Point→ℕ) := (handles_reports f pat.left pat.right pat.retired).symm
    have idEq : pat.retired.flatMap (fun c => c.points.map tag)=pat.retired.flatMap (fun c => c.points.map tag') := by
      rw [ids,ids];exact handles_congr _ fun _ m _ ha => (inside m ha).1
    simp only [Removed.symbolic,ep,←idEq,←named.1,List.mem_cons,List.not_mem_nil,or_false]
    refine ⟨trivial,?_⟩
    rintro a (rfl|rfl)
    · intro i hi;rw [ids] at hi;obtain ⟨_,r,m,a,ha,rfl,_⟩ := mem_reportHandles.mp hi;exact (inside m ha).2
    · exact named.2

theorem promotions_time_tags (zs : List Promotion) (f g : Point→ℕ) : (emitPromotions f zs).time=(emitPromotions g zs).time := by
  induction zs with | nil => rfl | cons z zs ih => simp only [emitPromotions,Promotion.emit,ih]

theorem Added.emit_tags {σ rep dep} (z : Added (σ:=σ) rep dep) (a b : Point→ℕ) (eq : z.symbolic a=z.symbolic b) : z.emit a=z.emit b := by
  apply TimeM.ext
  · exact (z.emit_ok a).1.trans (eq.trans (z.emit_ok b).1.symm)
  · simp only [emit,promotions_time_tags z.joins a b]

theorem Removed.emit_tags {σ rep dep} (z : Removed (σ:=σ) rep dep) (a b : Point→ℕ) (eq : z.symbolic a=z.symbolic b) : z.emit a=z.emit b := by
  apply TimeM.ext
  · exact (z.emit_ok a).1.trans (eq.trans (z.emit_ok b).1.symm)
  · cases e : z.patch <;> simp only [emit,e]

end DCH.Parametric.Outer.Catalog
