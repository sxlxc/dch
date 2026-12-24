module

public import DCH.Queries.Machine.Output
import Mathlib.Tactic

/-! Marshal a search argument from saved expressions, run the selected
chart kernel on the same physical heap, and retain all saved coordinates. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.Workspace
open PointerMachine IntervalTree Envelope

inductive Search | vertical | contact

def Search.valid (k : Frame) (rev : Bool) (S : Finset Point) (a b : ℝ) (ans : Option Point) : Search → Prop
  | .vertical => DirectionalAnswer (chartSet S k rev) (a/b) ans
  | .contact => (activity (chartSet S k rev) (a,b)).Nonempty → BoundAnswer (chartSet S k rev) (a,b) ans

def Search.search (C : Kernel K F) (k : Frame) (rev : Bool) : Search → Routine (9+K) F
  | .vertical => Routine.seq (port 0) ((normSlope F).bank K) (C.vertical k rev)
  | .contact => C.contact k rev

theorem Search.search_runs (mode : Search) (C : Kernel K F) {I S time space}
    (vertical : VerticalSpec C I S time space) (contact : ContactSpec C I S time space)
    (k : Frame) (rev : Bool) {s : Memory K F} {a b : ℝ} (xy : Argument s (a,b)) (rep : I (saved s)) :
    ∃ u ans, (mode.search C k rev).Runs s u (time+11) space ∧ I (saved u) ∧ PointReply u ans ∧
      mode.valid k rev S a b ans := by
  cases mode with
  | contact =>
    obtain ⟨u,ans,r,h,p,ok⟩ := contact.query k rev s _ rep xy
    exact ⟨u,ans,r.mono (by omega) le_rfl,h,p,ok⟩
  | vertical =>
    obtain ⟨v,norm,held,valid⟩ := normalize_runs xy
    obtain ⟨u,ans,r,h,ok,p⟩ := vertical.query k rev v _ (held ▸ rep) valid
    have size := saved_size held
    have before := r.input_size
    exact ⟨u,ans,(Routine.seq_runs (port 0) norm r).mono (by omega) (by omega),h,p,ok⟩

def issue (C : Kernel K F) (T : ℕ) (mode : Search) (k : Frame) (rev : Bool) (a b : Scalar V) :
    Routine (Registers K V T) F :=
  Routine.seq (io 0) (args K T F a b) ((mode.search C k rev).bank _)

theorem issue_runs (mode : Search) (C : Kernel K F) {I S time space}
    (vertical : VerticalSpec C I S time space) (contact : ContactSpec C I S time space)
    (k : Frame) (rev : Bool) (a b : Scalar V) (v : Fin V → ℝ) {s : Mem K V T F}
    (typed : Typed s v) (rep : I (saved s.base)) (fa : a.cells≤T+1) (fb : b.cells≤T+1) :
    ∃ u ans, (issue C T mode k rev a b).Runs s u (time+2*(a.cells+b.cells)+17) space ∧
      I (saved u.base) ∧ PointReply u.base ans ∧ Typed u v ∧ mode.valid k rev S (a.eval v) (b.eval v) ans := by
  obtain ⟨m,ready,keep,xy,types⟩ := args_runs a b v typed fa fb
  obtain ⟨n,ans,call,rest,reply,correct⟩ := mode.search_runs C vertical contact k rev xy (keep ▸ rep)
  let u := n.extend m.extra
  have linked := (mode.search C k rev).bank_runs m.extra call
  rw [Store.extend_base] at linked
  have cap := call.input_size
  have same : m.size=s.size := saved_size keep
  have typed' : Typed u v := by
    intro i
    simpa [u,Store.extend,slot,Store.extra] using types i
  refine ⟨u,ans,(Routine.seq_runs (io 0) ready linked).mono (by omega) ?_,?_,?_,typed',correct⟩
  · change m.size≤space at cap
    omega
  · simpa [u] using rest
  · simpa [u] using reply

def slotX (j : Fin B) := Fin.castAdd B j
def slotY (j : Fin B) := Fin.natAdd B j

def setPair (v : Fin (B+B) → ℝ) (j : Fin B) (p : Point) : Fin (B+B) → ℝ :=
  Function.update (Function.update v (slotX j) p.1) (slotY j) p.2

def capture (K T F : ℕ) (j : Fin B) : Routine (Registers K (B+B) T) F :=
  Assignment.sequence (io 0) F [.copy (io 1) (slot (slotX j)),.copy (io 2) (slot (slotY j))]

theorem capture_runs (j : Fin B) (v : Fin (B+B) → ℝ) {s : Mem K (B+B) T F} (typed : Typed s v)
    {p : Point} (arg : Argument s.base p) :
    ∃ t, (capture K T F j).Runs s t 4 s.size ∧ t.base=s.base ∧ Typed t (setPair v j p) := by
  let x := slot (K:=K) (T:=T) (slotX j)
  let y := slot (K:=K) (T:=T) (slotY j)
  let m := s.put x (.scalar p.1)
  let u := m.put y (.scalar p.2)
  have px : s.reg (io 1)=.scalar p.1 := arg.1
  have py : s.reg (io 2)=.scalar p.2 := arg.2
  have ne : io (K:=K) (V:=B+B) (T:=T) 2 ≠ x := leftSlot (port 2) _
  have code : Assignment.execute s [.copy (io 1) x,.copy (io 2) y]=some u := by
    simp [Assignment.execute,Assignment.eval,px,py,u,m,Store.put,Function.update_of_ne ne]
  refine ⟨u,(Assignment.sequence_runs (io 0) _ code).1,?_,?_⟩
  · simp only [u,m,Store.put,Store.base,Store.mk.injEq,and_true]
    funext h
    exact (Function.update_of_ne (leftSlot h (slotY j)) ..).trans (Function.update_of_ne (leftSlot h (slotX j)) ..)
  · intro i
    have inj : Function.Injective (slot (K:=K) (V:=B+B) (T:=T)) := fun a b e => by
      apply Fin.ext
      have eq := congrArg Fin.val e
      simpa [slot] using eq
    by_cases iy : i=slotY j
    · subst i; simp [u,y,Store.put,setPair]
    by_cases ix : i=slotX j
    · subst i
      simp [u,m,x,y,Store.put,setPair,Function.update_of_ne iy,Function.update_of_ne (inj.ne iy)]
    · simpa [u,m,x,y,Store.put,setPair,Function.update_of_ne iy,Function.update_of_ne ix,
        Function.update_of_ne (inj.ne iy),Function.update_of_ne (inj.ne ix)] using typed i

end DCH.Primal.Physical.Workspace
