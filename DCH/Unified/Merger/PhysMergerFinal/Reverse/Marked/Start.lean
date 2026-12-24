module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Live
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Marked.Across
import Mathlib.Tactic

/-! The prepass starts at the left end of the support edge of an equality. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine
open DCH.Unified.JoinDelete Cleanup
open Refine MergerCharges
open FingerTree24Mut (Step)
open SymbolicApply
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
variable {f g u o base h : Heap} {i n : ℕ} {r : TieBookWrapper.Row}
    {ptr stop next : Word} {s t : State} {low mid up : ℝ}
    {x : Data} {sd : Bool} {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
    {w : Loc} {loc : Point → Loc} {vs : List Loc} {z : Point}
    {j : Refine.Job S T H} {js : List (Refine.Job S T H)}

open Index (Span Tight Track sites top)
structure Site (x : Data) (sd : Bool) (τ : Params) (f o : Heap) (loc : Point → Loc)
    (j : Refine.Job S T H) : Prop where
  lane : j.z.inner.Sublist (x.lane sd)
  ordered : j.z.inner.Pairwise (fun p q => (p.eval τ).1 < (q.eval τ).1)
  inside : ∀ w ∈ j.z.inner, (w.eval τ).1 ∈ Set.Icc j.a.point.1 j.d.point.1
  dom : ∀ w ∈ j.z.inner, InnerSpan (UpperChain (Ribbon.reps x (!sd) τ)) (w.eval τ).1
  span : ∃ row, f.lookup j.z.hi.vertex.addr = some row ∧
    Span f (row 1) (.ptr j.z.lo.vertex.addr) j.z.inner
  start : ∃ z r, field o j.z.addr 7 = .ptr (loc z).addr ∧ f.lookup (loc z).addr = some r ∧
    r 2 = .ptr (loc z).cache ∧ Tight (Ribbon.reps x (!sd) τ) ∅ z j.a.point.1

def unit : Machine := .seq (port 27) (Index.prepare.toRoutine (port 27)) across

theorem prepare_runs (site : Site x sd τ f o loc j)
    (tr : Track f base o s g n) (list : Worklist o (sites (j::js)))
    (head : bankRegs s 0 = top (j::js)) (zero : bankRegs s 15 = .nil) :
    ∃ v stop z, (Index.prepare.toRoutine (port 27)).Runs s v 15 s.size ∧ Track f base o v g n ∧
      Span f stop (.ptr j.z.lo.vertex.addr) j.z.inner ∧ Tight (Ribbon.reps x (!sd) τ) ∅ z j.a.point.1 ∧
      bankRegs v 1 = .ptr j.z.lo.vertex.addr ∧ bankRegs v 2 = stop ∧
      bankRegs v 12 = .ptr (loc z).cache ∧ bankRegs v 0 = top js ∧ bankRegs v 15 = .nil := by
  obtain ⟨⟨p,q,l,d,a,b,header,low,high_⟩,_⟩ := list
  obtain ⟨z,_,ptr,rd,ca,tight⟩ := site.start
  obtain ⟨row,rh,span⟩ := site.span
  obtain ⟨_,sl,el,_⟩ := tr.safe.read rd
  obtain ⟨_,sh,eh,_⟩ := tr.safe.read rh
  have val := (el 2 (by decide) (by decide)).trans ca
  have he := eh 1 (by decide) (by decide)
  have left : l = .ptr (loc z).addr := by rw [field,header] at ptr;exact ptr
  let v := (((((((s.put (high 1) (.ptr j.z.lo.addr)).put (high 1) (.ptr j.z.lo.vertex.addr)).put
    (high 2) (.ptr j.z.hi.addr)).put (high 2) (.ptr j.z.hi.vertex.addr)).put (high 2) (row 1)).put
    (high 12) l).put (high 12) (.ptr (loc z).cache)).put (high 0) (top js)
  have ev : Index.prepare.exec s = some v := by
    change s.reg (high 0) = .ptr j.z.addr at head
    have h2 : siteRow j.z p q l d (top js) 2 = .ptr j.z.lo.addr := rfl
    have h3 : siteRow j.z p q l d (top js) 3 = .ptr j.z.hi.addr := rfl
    have h7 : siteRow j.z p q l d (top js) 7 = .ptr (loc z).addr := left
    have h9 : siteRow j.z p q l d (top js) 9 = top js := rfl
    have lo4 : boundRow j.z.lo a 4 = .ptr j.z.lo.vertex.addr := rfl
    have hi4 : boundRow j.z.hi b 4 = .ptr j.z.hi.vertex.addr := rfl
    have hdr : s.heap.lookup j.z.addr = some (siteRow j.z p q l d (top js)) := tr.own _ _ header
    simp (disch := first | exact apart _ _ | exact (apart _ _).symm | apply Exact.high_ne; decide | apply Fusion.ports; decide | decide)
      [Index.prepare,Step.seqList,Step.exec,Store.put,v,head,hdr,h2,h3,h7,h9,lo4,hi4,tr.own _ _ low,
        tr.own _ _ high_,tr.inc _ _ sl,tr.inc _ _ sh,val,he]
  have e (s : State) (k : Fin 32) : bankRegs s k = s.reg (high k) := rfl
  refine ⟨v,row 1,z,(Step.sound _ _ ev).1,tr.move rfl ?_,span,tight,?_⟩
  · simp (disch := first | exact apart _ _ | exact (apart _ _).symm | apply Exact.high_ne; decide | apply Fusion.ports; decide | decide) [e,v,Store.put]
  change s.reg (high 15) = _ at zero
  simp (disch := first | exact apart _ _ | exact (apart _ _).symm | apply Exact.high_ne; decide | apply Fusion.ports; decide | decide) [e,v,Store.put,zero]

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
