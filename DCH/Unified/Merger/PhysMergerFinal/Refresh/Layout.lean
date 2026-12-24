module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Write
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Scanned
import Mathlib.Tactic

/-! The two writes use distinct records of this site. Ownership is unchanged, including the order of the record identifiers. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {q : Exact.Query} {z : SiteData} {back : Bool} {l a d : Line}
  {h : Heap} {x : Data} {sd : Bool} {p u : Word} {xs ys : List SiteData}


structure Live (z : SiteData) (back : Bool) (l : Line) : Prop where
  nd : z.ids.Nodup
  link : (boundary z back).line = some l

theorem Live.in_lines (live : Live z back l) : l ∈ z.lo.line ∨ l ∈ z.hi.line := by
  cases back
  · exact .inl live.link
  exact .inr live.link

theorem Live.split (live : Live z back l) :
    z.addr ≠ z.lo.addr ∧ z.addr ≠ z.hi.addr ∧ z.lo.addr ≠ z.hi.addr ∧
    l.addr ≠ z.addr ∧ l.addr ≠ z.lo.addr ∧ l.addr ≠ z.hi.addr ∧
    ∀ a ∈ (boundary z (!back)).line, a.addr ≠ l.addr := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp live.nd).1).1
  have eq := live.link
  cases back
  · change z.lo.line = some l at eq
    rw [eq] at nd
    simp only [Option.map_some,Option.toList_some,List.cons_append,List.nil_append,
      List.nodup_cons,List.mem_cons,not_or] at nd
    refine ⟨nd.1.1,nd.1.2.1,nd.2.1.1,Ne.symm nd.1.2.2.1,Ne.symm nd.2.1.2.1,Ne.symm nd.2.2.1.1,?_⟩
    intro a mem same
    apply nd.2.2.2.1
    simp [show z.hi.line = some a from mem,same]
  change z.hi.line = some l at eq
  rw [eq] at nd
  have away := (List.nodup_append.mp nd).2.2
  have part := (List.nodup_append.mp (List.nodup_append.mp nd).1).1
  simp at part
  have off (i) (mi : i ∈ [z.addr,z.lo.addr,z.hi.addr] ++ (z.lo.line.map Line.addr).toList) :
      i ≠ l.addr := away i mi _ (by simp)
  exact ⟨part.1.1,part.1.2,part.2,(off _ (by simp)).symm,(off _ (by simp)).symm,
    (off _ (by simp)).symm,fun a m => off _ (by simp [show z.lo.line = some a from m])⟩

theorem Live.diff (live : Live z back l) : (boundary z back).addr ≠ l.addr := by
  obtain ⟨_,_,_,_,a,b,_⟩ := live.split
  cases back;exact a.symm;exact b.symm

theorem Live.ids (live : Live z back l) (q : Exact.Query) : (update z back l q).ids = z.ids := by
  have eq := live.link
  cases back <;> simp [DisjointCoreFront.boundary] at eq <;> simp [SiteData.ids,update,bound,line,eq]

theorem Live.mem (live : Live z back l) :
    (boundary z back).addr ∈ Trim.fixed z ∧ l.addr ∈ Trim.fixed z := by
  have eq := live.link
  cases back <;> simp [DisjointCoreFront.boundary] at eq <;> simp [Trim.fixed,DisjointCoreFront.boundary,eq]

theorem away {i : ℕ} (notDesc : i ≠ (boundary z back).addr) (notLine : i ≠ l.addr) :
    (write h z back l q).lookup i = h.lookup i := by
  rw [write,Finmap.lookup_insert_of_ne _ notDesc,Finmap.lookup_insert_of_ne _ notLine]

theorem Live.preserve (live : Live z back l) {i : ℕ} (notMem : i ∉ z.ids) :
    (write h z back l q).lookup i = h.lookup i :=
  away (fun e => notMem (e.symm ▸ List.mem_append_left _ live.mem.1))
    (fun e => notMem (e.symm ▸ List.mem_append_left _ live.mem.2))

theorem Live.rows (live : Live z back l) (work : Worklist h (xs ++ z::ys))
    (pay : StampedPayload x sd h z p u) : Rows h z back l := by
  have site : Worklist h (z::ys) := by
    induction xs with
    | nil => exact work
    | cons _ _ ih => exact ih work.2
  obtain ⟨⟨_,_,_,_,_,_,hdr,lo,hi⟩,_⟩ := site
  refine ⟨⟨_,hdr,by cases back <;> rfl⟩,?_,live.link,pay.lines l live.in_lines,live.diff⟩
  cases back
  · exact ⟨_,lo⟩
  exact ⟨_,hi⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
