module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.JoinedRun
import Mathlib.Tactic

/-! Install the restored tree or joined descriptor in the same queue
record. The worklist link and the two boundary pointers are untouched. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open ColumnRay TwoPhaseEngine
open FingerTree24Mut (Step)
open SplitterFast (fastSplitter Wrapped JoinedRep)
open scoped Classical

variable {s t : State} {z y : SiteData} {l r w p q : Word} {v : Loc}
  {pre post vs : List Loc} {east back cl : Bool} {f g : Heap} {x : Data} {sd : Bool}
  {ks : List ℝ} {far phi : ℕ}

def publish (sd : Bool) : Step R_tp 10 := .seqList [
  .clear (port 1),
  .ifEq (port 29) (port 1) (.const (Candidate.openCode sd) (port 1))
    (.const (Candidate.closedCode sd) (port 1)),
  .write (high 0) 6 (port 1),.write (high 0) 0 (port 24),
  .write (high 0) 1 (port 25),.write (high 0) 4 (port 0),.copy (high 0) (port 0)]

def updated (z : SiteData) (vs : List Loc) (ks : List ℝ) (root : Word)
    (phi : ℕ) (g : Heap) (cl : Bool) :=
  {Walk.trim z vs ks root phi g with closed := cl}

def load : Step R_tp 10 := .read (high 0) 4 (port 0)

def run (sd back : Bool) : Machine := .seq (port 27) (load.toRoutine (port 27))
  (.seq (port 27) (code back) ((publish sd).toRoutine (port 27)))

theorem publish_runs (ptr : bankRegs s 0 = .ptr z.addr)
    (head : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (flags : Handoff.flags z = (.scalar (Candidate.closedCode sd),.scalar (Candidate.openCode sd)))
    (ind : s.reg (port 29) = if cl then .scalar 1 else .nil)
    (vs : List Loc) (ks : List ℝ) (phi : ℕ) (g : Heap) :
    let y := updated z vs ks ((low s).reg 0) phi g cl
    ∃ t, ((publish sd).toRoutine (port 27)).Runs s t 14 s.size ∧ saved t = saved s ∧
      t.heap = s.heap.insert z.addr (siteRow y ((low s).reg 24) ((low s).reg 25) l r w) := by
  intro y
  let t : State := ⟨((s.put (port 1) y.flags).put (port 0) (.ptr z.addr)).reg,
    s.heap.insert z.addr (siteRow y ((low s).reg 24) ((low s).reg 25) l r w)⟩
  have row : Function.update (Function.update (Function.update (Function.update
      (siteRow z p q l r w) 6 y.flags) 0 (s.reg (port 24))) 1 (s.reg (port 25))) 4
      (s.reg (port 0)) = siteRow y ((low s).reg 24) ((low s).reg 25) l r w := by
    funext j
    fin_cases j <;> rfl
  change s.reg (slot (laneReg 0)) = _ at ptr
  have ev : (publish sd).exec s = some t := by
    cases cl
    · have flag : Word.scalar (Candidate.openCode sd) = y.flags := (congrArg Prod.snd flags).symm
      simp (disch := first | exact apart _ _ | apply Fusion.ports;decide)
        [publish,Step.seqList,Step.exec,Store.put,t,high,ptr,head,flag,row,ind]
    have flag : Word.scalar (Candidate.closedCode sd) = y.flags := (congrArg Prod.fst flags).symm
    simp (disch := first | exact apart _ _ | apply Fusion.ports;decide)
      [publish,Step.seqList,Step.exec,Store.put,t,high,ptr,head,flag,row,ind]
  refine ⟨t,(Step.sound _ _ ev).1,?_,rfl⟩
  funext i
  simp [t,Fusion.reg_saved,Store.put,apart]

theorem Packed.ready {es : CertRefine.SplitterIO.Entries}
    (ok : Packed (low s) back es far phi g cl) :
    s.reg (port 29) = (if cl then .scalar 1 else .nil) ∧
    ∀ vs ks, ks.zip (vs.map fun v : Loc => Word.ptr v.cache) = es →
    let y := updated z vs ks ((low s).reg 0) phi g cl
    Opening.Represents y ((low s).reg 24) ((low s).reg 25) ∧
    (cl = true → ∃ c, fastSplitter.closed y.handle y.entries c phi g ∧
      c.redEnd.val = c.beforeBlue.val ∧
      (if back then c.redEnd.val = far else c.redEnd.val + far = y.entries.length)) := by
  constructor
  · cases cl <;> exact ok.1
  intro vs ks eq y
  change y.entries = es at eq
  rw [←eq] at ok
  rw [Opening.Represents,show y.closed = cl from rfl]
  cases cl
  · exact ⟨ok.2,by simp⟩
  obtain ⟨_,ne,c,tree,e,j⟩ := ok
  exact ⟨⟨true,c,tree⟩,fun _ => ⟨c,.inr ⟨ne,true,tree⟩,e,j⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
