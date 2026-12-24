module

public import DCH.Merger.Machine.LostEqualityCache
public import DCH.Merger.Machine.LostEqualityWindowSweep

/-! Split the cached assignments at the actual two published site
boundaries. The stable exterior lists retain their assignments even when
the repaired archive gives their geometrical equalities a different type. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice BridgeCode LostEquality Historical Set GuardIndex Overlay
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "E" => EdgeEquality S V G
local notation "End" => SiteEnd S V G

def siteLog (v : SiteRow) : Log :=
  match v.ends with
  | none=>[]
  | some (a,b)=> ((destination true a b).map (fun z => ((z.point,true),a.addr))).toList++
      ((destination false b a).map (fun z => ((z.point,false),b.addr))).toList

theorem SiteImage.physical_log {row : E→EndRow} (cols : ∀e,(row e).column=e.point.1) {a b : End} {ss : Sites table a b} {xs}
    (img : SiteImage row ss xs) : logOf row ss=xs.flatMap siteLog := by
  have left (l r : E) : ((writeLeft l r (row l).pair).map (fun v => (v.key,(row v.contact).addr)))=
      ((destination true (row l) (row r)).map (fun z => ((z.point,true),(row l).addr))).toList := by
    cases h : (row l).edge with
    | none => simp [writeLeft,EndRow.pair,destination,EndRow.inside,h]
    | some pair => by_cases ok : pair.2.point.1<r.point.1 <;> simp [writeLeft,destination,EndRow.pair,EndRow.inside,EndRow.outside,accepted,h,cols,ok,Entry.key]
  have right (l r : E) : ((writeRight l r (row r).pair).map (fun v => (v.key,(row v.contact).addr)))=
      ((destination false (row r) (row l)).map (fun z => ((z.point,false),(row r).addr))).toList := by
    cases h : (row r).edge with
    | none => simp [writeRight,EndRow.pair,destination,EndRow.inside,h]
    | some pair => by_cases ok : l.point.1<pair.1.point.1 <;> simp [writeRight,destination,EndRow.pair,EndRow.inside,EndRow.outside,accepted,h,cols,ok,Entry.key]
  induction img with
  | nil => rfl
  | forward v nil_ _ _ _ _ ih => simpa only [logOf,rows,List.flatMap_cons,siteLog,nil_,List.nil_append] using ih
  | reverse v ends _ _ _ ih => simp only [logOf,rows,boundary,List.map_append,left,right,List.flatMap_cons,siteLog,ends,logOf] at ih ⊢;rw [ih]

theorem SiteImage.split {row : E→EndRow} {a b c : End} (l : Sites table a b) (r : Sites table b c) {xs}
    (img : SiteImage row (l.append r) xs) : ∃before after_,xs=before++after_ ∧ SiteImage row l before ∧ SiteImage row r after_ := by
  induction l generalizing xs with
  | done => exact ⟨[],xs,rfl,.nil _,img⟩
  | @step p q z cell tail ih =>
    cases cell with
    | forward p q store ok width =>
      cases img with
      | forward v no _ _ _ rest =>
        obtain ⟨head,after_,rfl,left,right⟩ := ih r rest
        exact ⟨v::head,after_,rfl,.forward v no store ok width left,right⟩
    | reverse e f width neg =>
      cases img with
      | reverse v ends _ _ rest =>
        obtain ⟨head,after_,rfl,left,right⟩ := ih r rest
        exact ⟨v::head,after_,rfl,.reverse v ends width neg left,right⟩

def wings {row : E→EndRow} {a b p q : End} {all_ : Sites table a b} (part : all_.Local p q) :=
  logOf row part.before++logOf row part.after

theorem log_union (row : E→EndRow) {a b p q : End} {ss : Sites table a b} (part : ss.Local p q) (v) :
    v∈logOf row ss ↔ v∈logOf row part.live ∨ v∈wings (row:=row) part := by
  simp only [part.same,logOf,rows_append,List.map_append,List.mem_append,wings]
  tauto

theorem log_apart (row : E→EndRow) (faces : ∀e,Facing e (row e).pair) {a b p q : End} {ss : Sites table a b}
    (part : ss.Local p q) (key) (i j : ℕ) (m : (key,i)∈logOf row part.live) : (key,j)∉wings (row:=row) part := by
  obtain ⟨w,mw,eq⟩ := List.mem_map.mp m
  intro same_
  rcases List.mem_append.mp same_ with pre|post
  · obtain ⟨u,mu,id⟩ := List.mem_map.mp pre
    exact separate_rows _ faces part.before part.live le_rfl mu mw ((Prod.mk.inj id).1.trans (Prod.mk.inj eq).1.symm)
  · obtain ⟨u,mu,id⟩ := List.mem_map.mp post
    exact separate_rows _ faces part.live part.after le_rfl mw mu ((Prod.mk.inj eq).1.trans (Prod.mk.inj id).1.symm)

theorem exterior_physical {row : E→EndRow} (cols : ∀e,(row e).column=e.point.1) {a b p q : End} {ss : Sites table a b}
    (part : ss.Local p q) {pre post} (left : SiteImage row part.before pre) (right : SiteImage row part.after post) :
    wings (row:=row) part=pre.flatMap siteLog++post.flatMap siteLog := by rw [wings,left.physical_log cols,right.physical_log cols]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
