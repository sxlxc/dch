module

public import DCH.Merger.Machine.LostEqualitySweep

/-! The physical sweep writes exactly the incidences specified by a
historical certificate. The locator lookup returns an optional old
equality record and needs no traversal of the source or the archive. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice BridgeCode LostEquality Historical Set Overlay
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "E" => EdgeEquality S V G
local notation "End" => SiteEnd S V G

def EndRow.pair (e : EndRow) := e.edge.map (fun ab => (ab.1.point,ab.2.point))

inductive SiteImage (row : E→EndRow) : {a b : End} → Sites table a b → List SiteRow → Prop
  | nil (a) : SiteImage row (.done a) []
  | forward {a b p} {s : Sites table b p} {xs} (v : SiteRow) (empty : v.ends=none)
      (r : Archived table a b) (sound width) (rest : SiteImage row s xs) :
      SiteImage row (.step (.forward a b r sound width) s) (v::xs)
  | reverse {e f : E} {b} {s : Sites table (.equality f) b} {xs} (v : SiteRow)
      (ends : v.ends=some (row e,row f)) (width neg) (rest : SiteImage row s xs) :
      SiteImage row (.step (.reverse e f width neg) s) (v::xs)

def edit (room : Point→ℕ) (side retire : Bool) (row : E→EndRow) (e : LostEquality.Entry E) : BridgeCode.Edit :=
  ⟨some (room e.pivot),field side e.right,output retire (row e.contact)⟩

theorem SiteImage.project {row : E→EndRow} (cols : ∀ e,(row e).column=e.point.1)
    (room : Point→ℕ) (side retire : Bool) {a b : End} {ss : Sites table a b} {xs} (img : SiteImage row ss xs)
    (h : Storage) : patch room side retire xs h =
      applyEdits h ((rows (fun e => (row e).pair) ss).map (edit room side retire row)) := by
  have left (e f : E) (k : Storage) :
      paint k room side true (row e) (row f) (output retire (row e))=
        applyEdits k ((writeLeft e f (row e).pair).map (edit room side retire row)) := by
    cases r : (row e).edge with
    | none => simp [paint,destination,EndRow.inside,EndRow.pair,r,writeLeft,applyEdits]
    | some pair =>
      by_cases ok : pair.2.point.1<f.point.1 <;>
        simp [paint,destination,EndRow.inside,EndRow.outside,accepted,EndRow.pair,r,writeLeft,applyEdits,edit,Edit.apply,cols,ok]
  have right (e f : E) (k : Storage) :
      paint k room side false (row f) (row e) (output retire (row f))=
        applyEdits k ((writeRight e f (row f).pair).map (edit room side retire row)) := by
    cases r : (row f).edge with
    | none => simp [paint,destination,EndRow.inside,EndRow.pair,r,writeRight,applyEdits]
    | some pair =>
      by_cases ok : e.point.1<pair.1.point.1 <;>
        simp [paint,destination,EndRow.inside,EndRow.outside,accepted,EndRow.pair,r,writeRight,applyEdits,edit,Edit.apply,cols,ok]
  induction img generalizing h with
  | nil => rfl
  | forward v empty _ _ _ _ ih => simpa only [patch,List.foldl_cons,paintSite,empty,rows] using ih h
  | reverse v ends _ _ _ ih =>
    simp only [patch,List.foldl_cons,paintSite,ends] at *
    rw [ih,right,left]
    simp only [rows,boundary,List.map_append,applyEdits,List.foldl_append]

theorem SiteImage.length_eq {row : E→EndRow} {a b : End} {ss : Sites table a b} {xs} (img : SiteImage row ss xs) :
    xs.length=ss.records.length := by induction img <;> simp_all [Sites.records]

private theorem right_injective (side : Bool) : Function.Injective (field side) := by
  intro x y;cases side <;> cases x <;> cases y <;> decide

theorem absent_read {row : E→EndRow} (room : Point→ℕ) (side retire : Bool) (xs : List (LostEquality.Entry E))
    (p : Point) (d : Bool) (apart : ∀ x∈xs,room x.pivot=room p → x.pivot=p)
    (none_ : ∀ e : E, (⟨p,d,e⟩ : LostEquality.Entry E)∉xs) (h : Storage) :
    read (applyEdits h (xs.map (edit room side retire row))) (room p) (field side d)=read h (room p) (field side d) := by
  apply edit_frame
  intro elem m
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  by_cases eq : room p=room x.pivot
  · right
    intro same
    have hd := right_injective side same
    have hp := apart x hx eq.symm
    obtain ⟨a,dir,e⟩ := x
    change a=p at hp
    change d=dir at hd
    exact none_ e (hp ▸ hd ▸ hx)
  · left;exact fun m => eq (Option.mem_some_iff.mp m).symm

theorem present_read {row : E→EndRow} (room : Point→ℕ) (side retire : Bool) (xs : List (LostEquality.Entry E))
    (p : Point) (d : Bool) (e : E) (mem : (⟨p,d,e⟩ : LostEquality.Entry E)∈xs)
    (apart : ∀ x∈xs,room x.pivot=room p → x.pivot=p)
    (unique : ∀ f : E, (⟨p,d,f⟩ : LostEquality.Entry E)∈xs → f=e) (h : Storage) (live : room p∈h.keys) :
    read (applyEdits h (xs.map (edit room side retire row))) (room p) (field side d)=some (output retire (row e)) := by
  induction xs generalizing h with
  | nil => contradiction
  | cons x xs ih =>
    let k := (edit room side retire row x).apply h
    change read (applyEdits k _) _ _=_
    have tail := fun t (ht : t∈xs) => apart t (.tail _ ht)
    by_cases more : (⟨p,d,e⟩ : LostEquality.Entry E)∈xs
    · exact ih more tail (fun j m => unique j (.tail _ m)) k (by simpa [k] using live)
    · obtain rfl := (List.mem_cons.mp mem).resolve_right more
      rw [absent_read room side retire xs p d tail (fun j m => more ((unique j (.tail _ m)) ▸ m)) k]
      simp [k,edit,Edit.apply,set_read live]

/-- Once a slab is swept, the physical room slot names exactly the
archived first inward equality for a strict interior pivot. A null seed
can come from fresh-room initialization or retirement of the old slab. -/
theorem index_reads {row : E→EndRow} (cols : ∀ e,(row e).column=e.point.1)
    (faces : ∀ e,Facing e (row e).pair) {a b : End} {ss : Sites table a b} {xs} (img : SiteImage row ss xs)
    (h : Storage) (room : Point→ℕ) (side d : Bool) {p z : Point}
    (edge : if d then Adjacent (upperVertices V) p z else Adjacent (upperVertices V) z p)
    (range : z.1∈Icc a.point.1 b.point.1) (inner : InnerSpan (UpperChain (discretize V G)) p.1)
    (pivot : roof (UpperChain S) p.1<roof (UpperChain (discretize V G)) p.1)
    (apart : ∀ x∈rows (fun e => (row e).pair) ss,room x.pivot=room p → x.pivot=p)
    (live : room p∈h.keys) (empty : read h (room p) (field side d)=some .nil) :
    let k := patch room side false xs h
    (roof (UpperChain S) z.1≤roof (UpperChain (discretize V G)) z.1 → read k (room p) (field side d)=some .nil) ∧
    ∀ e : E, roof (UpperChain (discretize V G)) z.1<roof (UpperChain S) z.1 →
      GuardIndex.Nearest (!d) ss.certs ss.equalities (.equality e) z.1 →
      read k (room p) (field side d)=some (.ptr (row e).addr) := by
  dsimp only
  rw [img.project cols]
  let xs' := rows (fun e => (row e).pair) ss
  have spec := rows_spec _ faces ss d edge range inner pivot
  constructor
  · intro outside
    exact (absent_read room side false xs' p d apart (fun e mem => outside.not_gt ((spec e).mp mem).1) h).trans empty
  · intro e below near
    exact present_read room side false xs' p d e ((spec e).mpr ⟨below,near⟩) apart
      (fun f m => equality_unique ((spec f).mp m).2 near) h live

/-- Execute the whole fragment once. Its frame and all subsequent locator
queries refer to the single output heap of that execution. -/
theorem sweep_correct (s : Mem) (side : Bool) {a b : End} {ss : Sites table a b}
    {row : E→EndRow} {xs} (img : SiteImage row ss xs)
    (cols : ∀ e,(row e).column=e.point.1) (faces : ∀ e,Facing e (row e).pair)
    (P : Set ℕ) (loc room : Point→ℕ) (st : Stream s.heap xs)
    (private_ : ∀ q,room q∈P) (public_ : ∀ q,loc q∉P)
    (stored : ∀ v∈xs,v.Private P ∧ contents s.heap loc room v)
    (cur : s.reg 52=rowHead xs) (nil_ : s.reg 44=.nil) (zero : s.reg 54=.scalar 0) :
    ∃ t,(sweep side false).Runs s t (63*ss.records.length+4) s.size ∧ Frame P s.heap t.heap ∧
      ∀ (d : Bool) (p z : Point),
        (if d then Adjacent (upperVertices V) p z else Adjacent (upperVertices V) z p) →
        z.1∈Icc a.point.1 b.point.1 → InnerSpan (UpperChain (discretize V G)) p.1 →
        roof (UpperChain S) p.1<roof (UpperChain (discretize V G)) p.1 →
        (∀ x∈rows (fun e => (row e).pair) ss,room x.pivot=room p → x.pivot=p) →
        room p∈s.heap.keys → read s.heap (room p) (field side d)=some .nil →
        (roof (UpperChain S) z.1≤roof (UpperChain (discretize V G)) z.1 →
          read t.heap (room p) (field side d)=some .nil) ∧
        ∀ e : E, roof (UpperChain (discretize V G)) z.1<roof (UpperChain S) z.1 →
          GuardIndex.Nearest (!d) ss.certs ss.equalities (.equality e) z.1 →
          read t.heap (room p) (field side d)=some (.ptr (row e).addr) := by
  obtain ⟨t,run,heap,frame⟩ := sweep_runs s side false xs P loc room st private_ public_ stored cur nil_ zero
  refine ⟨t,img.length_eq ▸ run,frame,?_⟩
  intro d p z adj range inner above apart live empty
  rw [heap]
  exact index_reads cols faces img s.heap room side d adj range inner above apart live empty

end DCH.Merger.Physical.PaperReplace.EqualityIndex
