module

public import DCH.Merger.Machine.ReplaceSymbolicArguments
import Mathlib.Tactic

/-! A search batch taking the already evaluated branch decisions of the native Replace. On a search the code uses the eight register values produced by the routing script. There is no point-indexed lookup in this execution relation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
open PointerMachine FingerTree.Code SourceSplice BridgeCode Overlay
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference
open BridgeCode.RequestHeap (World)
open FiniteQueue (Ticket)
open scoped Classical

variable {I Y : Inputs} {p : Point} {W : World} {C : RepairBatch.Context} {e : ExecutedSearch}
  {a : Args} {v : BridgeCode.Mem} {h k t : Storage}

namespace Native

/-- First the linked finite queue, then four fixed ray positions, then the gap. -/
structure Cursor where
  ticket : Word
  rays : List Ray
  gap : Bool

def start (v : Mem) : Cursor := ⟨v.reg 36,allRays,true⟩
def stop : Cursor := ⟨.nil,[],false⟩

inductive Next (v : Mem) : Cursor → Mem → Code → Cursor → ℕ → Prop where
  | finite {i : ℕ} {next : Word} (link : FingerTree.Code.read v.heap i 4=some next) :
      Next v ⟨.ptr i,allRays,true⟩ (v.put 36 (.ptr i)) CrossingRoute.prepare
        ⟨next,allRays,true⟩ 1
  | ray {i : Ray} {is : List Ray} :
      Next v ⟨.nil,i::is,true⟩ v (rayCode i) ⟨.nil,is,true⟩ 0
  | gap : Next v ⟨.nil,[],true⟩ v gapCode stop 0

/-- The first clock counts native argument preparation, the second counts
the symbolic search, attachment and list handling. -/
inductive Routed (v : Mem) :
    Cursor → Heap → List Bool → Heap → List (ℕ × ℕ) → ℕ → ℕ → Prop where
  | done {m : Heap} : Routed v stop m [] m [] 0 2
  | skip {c c' : Cursor} {input : Mem} {code : Code} {m z : Heap}
      {jobs : List Bool} {out : List (ℕ × ℕ)} {i n k : ℕ}
      (next : Next v c input code c' i) (tail : Routed v c' m jobs z out n k) :
      Routed v c m (false::jobs) z out (i+n) (4+k)
  | search {c c' : Cursor} {input ports : Mem} {code : Code} {m z : Heap}
      {jobs : List Bool} {res : ℕ × ℕ} {out : List (ℕ × ℕ)} {i n k t : ℕ}
      (next : Next v c input code c' i)
      (execute : (code.code 5).Runs input ports code.cost input.size)
      (raw : code.exec input=some ports)
      (one : Find m ports.reg res t)
      (tail : Routed v c' (attach m res).ret jobs z out n k) :
      Routed v c m (true::jobs) z (res::out)
        (code.cost+i+n) (4+(16+t+(attach m res).time)+k)

private inductive InputsReady (v : Mem) : Cursor → List (Option Args) → ℕ → Prop where
  | done : InputsReady v stop [] 0
  | step {c c' : Cursor} {input : Mem} {code : Code} {a : Option Args}
      {ps : List (Option Args)} {i j n : ℕ}
      (next : Next v c input code c' i) (load : Load v input code a j)
      (tail : InputsReady v c' ps n) :
      InputsReady v c (a::ps) (j+i+n)

private theorem prepend_rays {is : List Ray} {xs ys : List (Option Args)} {j k : ℕ}
    (rays : Rays v is xs j) (last : InputsReady v ⟨.nil,[],true⟩ ys k) :
    InputsReady v ⟨.nil,is,true⟩ (xs++ys) (j+k) := by
  induction rays with
  | done => rw [Nat.zero_add];exact last
  | cons head _ ih =>
    rw [List.cons_append,Nat.add_assoc]
    exact .step .ray head ih

private theorem prepend_tickets {cur : Word} {xs ys : List (Option Args)} {j k : ℕ}
    (tickets : Tickets v cur xs j) (last : InputsReady v ⟨.nil,allRays,true⟩ ys k) :
    InputsReady v ⟨cur,allRays,true⟩ (xs++ys) (j+k) := by
  induction tickets with
  | done => rw [Nat.zero_add];exact last
  | cons head link _ ih =>
    rw [List.cons_append,Nat.add_assoc]
    exact .step (.finite link) head ih

private theorem merge {cursor : Cursor} {ps : List (Option Args)} {n : ℕ}
    {m z : Heap} {out : List (ℕ × ℕ)} {k : ℕ}
    (inputs : InputsReady v cursor ps n) (run : Batch v.reg m ps z out k) :
    Routed v cursor m (ps.map Option.isSome) z out n k := by
  induction inputs generalizing m z out k with
  | done => cases run;exact .done
  | step next load _ ih =>
    cases run with
    | skip rest =>
      cases load
      rw [Nat.zero_add]
      exact .skip next (ih rest)
    | search hit rest =>
      cases load with
      | run exec snapshot =>
        cases hit with
        | write find_ => exact .search next (Script.sound _ 5 exec).1 exec (snapshot.find find_) (ih rest)

theorem Feed.route {ps : List (Option Args)} {n : ℕ} {m z : Heap} {out : List (ℕ × ℕ)} {k : ℕ}
    (feed : Feed v ps n) (run : Batch v.reg m ps z out k) :
    Routed v (start v) m (ps.map Option.isSome) z out n k := by
  obtain ⟨xs,ys,arg,i,j,l,rfl,tickets,rays,gap,rfl⟩ := feed
  rw [List.append_assoc] at run ⊢
  rw [Nat.add_assoc]
  exact merge (prepend_tickets tickets (prepend_rays rays (.step .gap gap .done))) run

private theorem mask {jobs : List (Option ExecutedSearch)} {ps : List (Option Args)}
    (ports : List.Forall₂ (Fits Y W) jobs ps) : ps.map Option.isSome=jobs.map Option.isSome := by
  induction ports with
  | nil => rfl
  | @cons job arg _ _ fit _ ih =>
    rw [List.map_cons,List.map_cons,ih]
    cases job <;> cases arg <;> first | rfl | contradiction

end Native

theorem Journal.route {j : Journal} {loc : Point → ℕ} {chain : Bool → List Cell} {d : Bool}
    {s : Specialized.Setting} {D : Finset Tie.Payload} {m z : Heap} {k : ℕ}
    (history : j.Logged I Y p loc chain h) (eligible : Eligible j I Y p d)
    (dis : exclusive Y)
    (batch : Performed Y j.C.toWorld s D j.start m (j.finite_++j.rays++[j.gap]) k z) :
    ∃out n,Native.Routed j.start (Native.start j.start) m
      ((j.finite_++j.rays++[j.gap]).map Option.isSome) z out n k ∧
      n≤j.native ∧ out.map (contacts s z)=landings (j.finite_++j.rays++[j.gap]) := by
  obtain ⟨ps,out,n,feed,fee,ports,trace,answers⟩ := supplied_batch history eligible dis batch
  exact ⟨out,n,Native.mask ports ▸ feed.route trace,fee,answers⟩

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
