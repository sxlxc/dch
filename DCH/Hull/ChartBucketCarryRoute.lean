module

public import DCH.Hull.ChartBucketCarryLaunch
import Mathlib.Tactic

/-! A positive-height endpoint command. Select the branch by the
historical comparator, allocate the terminal on a miss, and perform
all structural carries in that same execution. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

open BucketMemory.Native.Historical (SideAt)
local notation "p" => NavigationRoute.port
abbrev size := PageKeyMachine.Width+47+16+2
abbrev Wide := PointerMachine.Store size 6
abbrev Prog := Routine size 6

def bank (v : Full) (e : Fin 16→Word) (w : Fin 2→Word) : Wide := (v.extend e).extend w
def route (i : Fin 47) := Fin.castAdd 2 (Up.port i)
def banked (P : FullProg) : Prog := (P.bank 16).bank 2
def assign : Fin 65 ↪ Fin size := Fin.natAddEmb PageKeyMachine.Width
def perform : Prog := RegisterMap.program climb assign
def proceed : Prog := .seq (route 46) (banked enter) perform
def eq : Comparison size := .equal (route 2) (route 46)
def choose : Prog := .branch eq (banked clearFull) proceed
def program : Prog := .seq (route 46) (banked search) choose

theorem view (v : Full) (e : Fin 16→Word) (w : Fin 2→Word) :
    RegisterMap.gather assign (bank v e w)=(take v e).extend w := by
  rw [←Up.view]
  refine congrArg₂ PointerMachine.Store.mk ?_ rfl
  funext j
  refine Fin.addCases (m:=63) (n:=2) ?_ ?_ j
  · intro i
    change (bank v e w).reg (Fin.castAdd 2 (mapRegs i))=_
    simp only [bank,Store.extend,Fin.addCases_left]
    rfl
  · intro i
    have index : assign (Fin.natAdd 63 i)=Fin.natAdd (PageKeyMachine.Width+47+16) i := by
      ext
      change PageKeyMachine.Width+(63+i.val)=PageKeyMachine.Width+47+16+i.val
      omega
    change (bank v e w).reg (assign (Fin.natAdd 63 i))=_
    rw [index];simp only [bank,Store.extend,Fin.addCases_right]

theorem lift {v : Full} {e : Fin 16→Word} {w : Fin 2→Word} {z : State} {time peak}
    (run : climb.Runs ((take v e).extend w) z time peak) :
    ∃u,perform.Runs (bank v e w) u time peak ∧ RegisterMap.gather assign u=z := by
  rw [←view] at run
  have c := RegisterMap.runs climb assign (bank v e w).reg run
  rw [RegisterMap.store_gather] at c
  exact ⟨_,c,RegisterMap.gather_store ..⟩

theorem bank_runs {P : FullProg} (e : Fin 16→Word) (w : Fin 2→Word) {s t : Full} {time peak}
    (run : P.Runs s t time peak) : (banked P).Runs (bank s e w) (bank t e w) time peak :=
  (P.bank 16).bank_runs w (P.bank_runs e run)

def Result (c : Config) (fb : Row) (x : Leaf) (epoch : Epoch) (marker k : ℕ) (t : Tier (k+1))
    (s : Full) (u : Wide) :=
  (order c x (k+1) t=.eq ∧ u.heap=s.heap) ∨
    (order c x (k+1) t≠.eq ∧ Stopped c fb x epoch.tree.fresh marker (RegisterMap.gather assign u) (k+1) t)

def bill (N M : ℕ) (c : Config) (x : Leaf) (base k) (t : Tier k) :=
  searchTime N M c x k t+210+4*count c x k t+total c x base k t
def peak (c : Config) (x : Leaf) (base k) (t : Tier k) := 12+count c x k t+extra c x base k t

variable {c : Config} {epoch : Epoch} {fb : Row} {x : Leaf}
    {q source h : Rows 6} {k i marker N M : ℕ} {t : Tier (k+1)}
    {m : Fleet} {s : Full} {side : Word}

theorem falseBranch {P Q : Routine R F} {s t : PointerMachine.Store R F} {c k peak}
    (no : Comparison.target c s=some false) (path : Q.Runs s t k peak) :
    (Routine.branch c P Q).Runs s t (k+1) (max s.size peak) :=
  Routine.branch_runs (P:=P) (Q:=Q) no path

theorem program_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Archive c s.heap m epoch q fb) (ready : Stream.Stable c s.heap m epoch fb side)
    (root : epoch.tree.root=.live (k+1) t) (cached : Cached epoch.tree.extents (k+1) t)
    (term : Terms c s.heap fb (k+1) t) (unused : ¬c.active (epoch.tree.fresh+1))
    (logical : Packet.Current c epoch) (pos : 0<degree c.exponent)
    (prior_ : Preserves source q) (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : s.reg (p 22)=.ptr i) (atNode : s.reg (p 20)=c.root) (link : s.reg (p 21)=side)
    (degree_ : s.reg (p 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (access : Accessible c fb source epoch.tree.fresh h x k t)
    (origin : Preserves h s.heap) (young : ∀i∈h.keys,i<marker) (alive : Anchor.Held marker s.heap)
    (reg : Anchor.Free marker s.reg) (e : Fin 16→Word) (extra_ : Anchor.Free marker e)
    (w : Fin 2→Word) (free : Anchor.Free marker w) :
    ∃dst,program.Runs (bank s e w) dst (bill N M c x epoch.tree.fresh (k+1) t)
      (s.size+peak c x epoch.tree.fresh (k+1) t) ∧ Result c fb x epoch marker k t s dst := by
  obtain ⟨u,first,found,zero,test_⟩ := search_runs limit compareTime s old ready root x
    (input.mono prior_) query atNode link e
  have init := bank_runs e w first
  have guard_ : eq.target (bank u e w)=some (decide (order c x (k+1) t=.eq)) := by
    simpa only [eq,route,bank,Comparison.target,Store.extend,Fin.addCases_left,same] using! test_
  have cap := first.output_size
  have initial : (bank u e w).size=u.size := rfl
  unfold bill peak
  by_cases hit : order c x (k+1) t=.eq
  · rw [decide_eq_true hit] at guard_
    obtain ⟨z,call,heap⟩ := clearFull_runs found
    have branch_ := Routine.branch_runs (P:=banked clearFull) (Q:=proceed) guard_ (bank_runs e w call)
    have both := Routine.seq_runs (route 46) init branch_
    exact ⟨_,both.mono (by omega) (by omega),Or.inl ⟨hit,heap⟩⟩
  · rw [decide_eq_false hit] at guard_
    obtain ⟨v,post,b,q',call,entry⟩ := enter_runs s u old term unused (input.mono prior_) found zero hit
    obtain ⟨safe,held_⟩ := safe_call first reg alive
    obtain ⟨ok,kept⟩ := safe_call call safe held_
    obtain ⟨z,run,out⟩ := climb_runs entry degree_ root cached logical pos unused prior_ input access origin young
      kept ok e extra_ w free
    obtain ⟨dst,finish,agree⟩ := lift run
    have path := Routine.seq_runs (route 46) (bank_runs e w call) finish
    have branch_ := falseBranch (P:=banked clearFull) guard_ path
    have both := Routine.seq_runs (route 46) init branch_
    have bound := call.output_size
    exact ⟨_,both.mono (by omega) (by omega),Or.inr ⟨hit,agree.symm ▸ out⟩⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
