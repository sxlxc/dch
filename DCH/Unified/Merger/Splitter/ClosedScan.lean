module
public import DCH.Unified.Merger.Splitter.ClosedRound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

def loop (body : Program) := repeatWhileNeq (Color.port 29) (Color.port 27) (Color.port 27) body

theorem doneLoop {s : Mem} {body : Program} (eq : s.reg 29 = s.reg 27) :
    Run (loop body) s s 1 s.size := by
  intro e
  exact ⟨e,whileNeq_done (by simp [eq])⟩

theorem moreLoop {s t u : Mem} {body : Program} {w k a b : ℕ}
    (ne : s.reg 29 ≠ s.reg 27) (r : Run body s t w a) (d : Run (loop body) t u k b) :
    Run (loop body) s u (w+2+k) (max (max s.size a) (max t.size b)) := by
  intro e
  obtain ⟨f,go⟩ := r e
  obtain ⟨g,fin⟩ := d f
  exact ⟨g,whileNeq_step (by simpa using ne) go fin⟩

def restCode (oracle : Program) := loop (seq (liftCode prepareCode) (roundCode oracle))
def scanCode (oracle : Program) := seq (roundCode oracle) (restCode oracle)

variable {xs : List Item} {c : ProtectedColoring xs.length} {oracle : Program} {cost : ℕ}

def answer (s : Mem) (xs : List Item) {c : ProtectedColoring xs.length} :
    OracleArray.State.Reply c → Prop
  | .split i _ => s.reg 21 = ptr xs i ∧ s.reg 15 = num i
  | .pause next _ => s.reg 21 = .nil ∧ Ready s xs (Replay.atPos next)

def saved : OracleArray.State.Reply c → ℕ
  | .split .. => 0
  | .pause next _ => reserve (Replay.atPos next)

theorem scan_parts {s : Mem} {p : ℕ} {a f : Rows} (o : OpenTreeRep s xs p a f)
    (color : Oracle oracle cost f (s.reg 4) (s.reg 5) xs c) (st : OracleArray.State c)
    (r : Ready s xs (Replay.atPos st)) (read : OracleArray.Oracle c) :
    let reply := (st.query read).reply
    ∃ v t w, Run (roundCode oracle) s v (4*cost+85) s.size ∧
      Run (restCode oracle) v t w s.size ∧ Fixed s t ∧ answer t xs reply ∧
      4*cost+85+w+(1+cost)*saved reply ≤ (1+cost)*(reserve (Replay.atPos st)+90) := by
  obtain ⟨v,go,k,out⟩ := round_runs o color st r
  rw [←Replay.exact_step st read] at out
  dsimp only
  rw [OracleArray.State.query]
  split
  · rename_i i hit bound e
    rw [e,Replay.erase,Finished] at out
    have end_ := doneLoop (body:=seq (liftCode prepareCode) (roundCode oracle))
      (out.1.trans (k.rep o).null.symm)
    rw [k.size] at end_
    exact ⟨v,v,1,go,end_,k,out.2,by dsimp [saved];rw [Nat.mul_add];omega⟩
  · rename_i cover e
    rw [e,Replay.erase,Finished] at out
    have end_ := doneLoop (body:=seq (liftCode prepareCode) (roundCode oracle))
      (out.1.trans (k.rep o).null.symm)
    rw [k.size] at end_
    exact ⟨v,v,1,go,end_,k,out.2,by dsimp [saved];rw [Nat.mul_add];omega⟩
  · rename_i next inc lt e
    rw [e,Replay.erase,Finished] at out
    obtain ⟨u,prep,ku,b⟩ := prepare_runs (k.rep o) out.2 (good next)
    have fixed : Fixed v u := ⟨ku.heap,fun i hi => ku.reg i (by omega)⟩
    have co : Oracle oracle cost f (u.reg 4) (u.reg 5) xs c := by
      rw [(k.trans fixed).reg 4 (by decide),(k.trans fixed).reg 5 (by decide)]
      exact color
    obtain ⟨y,t,w,first,more,kt,ans,fee⟩ := scan_parts (fixed.rep (k.rep o)) co next b read
    have ne : v.reg 29 ≠ v.reg 27 := by rw [(k.rep o).null];exact out.1
    have step := moreLoop ne ((lifted prep).seq first) more
    have eq := (Replay.exact_step st read).symm
    rw [e,Replay.erase] at eq
    have pay := paid (good st) (good next) (by rw [span_eq,span_eq];exact lt) eq
    have credit := Nat.mul_le_mul_left (1+cost) pay
    rw [Nat.mul_add,Nat.mul_add] at credit
    have extra := Nat.le_mul_of_pos_left (effort (Replay.atPos next)) (by omega : 0 < 1+cost)
    have ys : y.size ≤ u.size := by obtain ⟨_,rr⟩ := first (fun _ => .nil);exact rr.output_size
    refine ⟨v,t,_,go,step.mono le_rfl (by rw [ku.size,k.size] at ys ⊢;simp [ys]),
      (k.trans fixed).trans kt,ans,?_⟩
    dsimp only
    rw [Nat.mul_add] at fee ⊢
    omega
termination_by st.width

theorem scan_runs {s : Mem} {p : ℕ} {a f : Rows} (o : OpenTreeRep s xs p a f)
    (color : Oracle oracle cost f (s.reg 4) (s.reg 5) xs c) (st : OracleArray.State c)
    (r : Ready s xs (Replay.atPos st)) (read : OracleArray.Oracle c) :
    let reply := (st.query read).reply
    ∃ t w, Run (scanCode oracle) s t w s.size ∧ OpenTreeRep t xs p a f ∧ answer t xs reply ∧
      w+(1+cost)*saved reply ≤ (1+cost)*(reserve (Replay.atPos st)+91) := by
  obtain ⟨v,t,w,go,more,k,ans,fee⟩ := scan_parts o color st r read
  exact ⟨t,_,(go.seq more).mono le_rfl (by simp),k.rep o,ans,by rw [Nat.mul_add] at fee ⊢;omega⟩

end DCH.Unified.Merger.Splitter.ClosedTree
