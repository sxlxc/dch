module

public import DCH.Hull.ChartBucketSeekRepair
import Mathlib.Tactic

/-! A positive-height endpoint call, from the published input ports
through either returning an exact hit or performing the first parent
repair. All decisions use allocated records and native comparisons. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (SideAt)
open scoped Classical
local notation "p" => NavigationRoute.port

abbrev Wide := PointerMachine.Store (PageKeyMachine.Width+47+16) 6
abbrev WideProg := Routine (PageKeyMachine.Width+47+16) 6
def port (j : Fin 47) := Fin.castAdd 16 (p j)
def mapRegs : Fin (49+14) ↪ Fin (PageKeyMachine.Width+47+16) := Fin.natAddEmb PageKeyMachine.Width
def upper : WideProg := RegisterMap.program upward mapRegs
def advance : WideProg := .seq (port 46) (enter.bank 16) upper
def same : Comparison (PageKeyMachine.Width+47+16) := .equal (port 2) (port 46)
def decideAtLeaf := Routine.branch same (clearFull.bank 16) advance
def search : FullProg := .seq (p 46) compareLeaf (testZero.routine 6)
def routine : WideProg := .seq (port 46) (search.bank 16) decideAtLeaf

theorem view (v : Full) (e : Fin 16→Word) :
    RegisterMap.gather mapRegs (v.extend e)=take v e := by
  refine congrArg₂ PointerMachine.Store.mk ?_ rfl
  funext j
  refine Fin.addCases (m:=47) (n:=16) ?_ ?_ j
  · intro i
    change (v.extend e).reg (Fin.castAdd 16 (p i))=(take v e).reg (Fin.castAdd 16 i)
    rw [take_reg];simp only [Store.extend,Fin.addCases_left]
  · intro i
    have eq : mapRegs (Fin.natAdd 47 i)=Fin.natAdd (PageKeyMachine.Width+47) i := by
      ext
      change PageKeyMachine.Width+(47+i.val)=PageKeyMachine.Width+47+i.val
      omega
    change (v.extend e).reg (mapRegs (Fin.natAdd 47 i))=(take v e).reg (Fin.natAdd 47 i)
    rw [eq];simp only [take,Store.extend,Fin.addCases_right]

theorem lift {v : Full} {e : Fin 16→Word} {z : Split.Log.Mem} {time space}
    (run : upward.Runs (take v e) z time space) :
    ∃w,upper.Runs (v.extend e) w time space ∧ RegisterMap.gather mapRegs w=z := by
  rw [←view] at run
  have call := RegisterMap.runs upward mapRegs (v.extend e).reg run
  rw [RegisterMap.store_gather] at call
  exact ⟨_,call,RegisterMap.gather_store ..⟩

variable {c : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {q : Rows 6} {m : Fleet}
    {i k N M : ℕ} {t : Sentinels.Symbolic.Tree (k+1)} {w : Word}

def searchTime (N M : ℕ) (c : Config) (x : Leaf) (k) (t : Sentinels.Symbolic.Tree k) :=
  price N M c x k t+2

theorem search_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Full) (old : Archive c s.heap m epoch q fb) (ready : Stream.Stable c s.heap m epoch fb w)
    (root : epoch.tree.root=.live (k+1) t) (x : Leaf)
    (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (query : s.reg (p 22)=.ptr i) (atNode : s.reg (p 20)=c.root) (side : s.reg (p 21)=w)
    (e : Fin 16→Word) :
    ∃u,search.Runs s u (searchTime N M c x (k+1) t) (s.size+1+count c x (k+1) t) ∧
      Decided c fb k t x i s u ∧ u.reg (p 46)=.scalar 0 ∧
      same.target (u.extend e)=some (decide (order c x (k+1) t=.eq)) := by
  obtain ⟨v,first,done,_,_⟩ := compareLeaf_runs limit compareTime s old ready t root x input query atNode side
  obtain ⟨u,last,_,marked,test,zero⟩ := mark done
  have both := Routine.seq_runs (p 46) first last
  refine ⟨u,both.mono le_rfl (max_le le_rfl first.output_size),marked,zero,?_⟩
  simpa only [same,port,equal,Comparison.target,Store.extend,Fin.addCases_left] using test

def Finished (c : Config) (epoch : Epoch) (fb : Row) (m : Fleet) (q : Rows 6) (w : Word) (x : Leaf)
    (k : ℕ) (t : Sentinels.Symbolic.Tree (k+1)) (i : ℕ) (s : Full) (e : Fin 16→Word) (dst : Wide)
    (time space : ℕ) :=
  (order c x (k+1) t=.eq ∧ dst.heap=s.heap ∧ Archive c dst.heap m (Split.inserted c epoch x) q fb ∧
    Stream.Stable c dst.heap m (Split.inserted c epoch x) fb w ∧
    c.potential m (Split.inserted c epoch x)=c.potential m epoch ∧ time=4*count c x (k+1) t+4 ∧ space=0) ∨
  ∃v : Full,∃post b q' duration,v.size≤s.size+12+count c x (k+1) t ∧ Entered c epoch fb q m k t x i s v post b q' ∧
    Ascended c post epoch fb x k t (take v e) (RegisterMap.gather mapRegs dst) duration space ∧
    time=167+1+duration+1

theorem run (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Full) (e : Fin 16→Word) (old : Archive c s.heap m epoch q fb)
    (ready : Stream.Stable c s.heap m epoch fb w) (root : epoch.tree.root=.live (k+1) t)
    (cached : Cached epoch.tree.extents (k+1) t) (term : Terms c s.heap fb (k+1) t)
    {source : Rows 6} (prior_ : BucketMemory.Native.Historical.Preserves source q)
    (editable : Editable c s.heap source fb k t) (unused : ¬c.active (epoch.tree.fresh+1))
    (logical : Packet.Current c epoch) (large : 256≤c.exponent)
    (x : Leaf) (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : s.reg (p 22)=.ptr i) (atNode : s.reg (p 20)=c.root) (side : s.reg (p 21)=w)
    (degree_ : s.reg (p 26)=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃dst time space,routine.Runs (s.extend e) dst (searchTime N M c x (k+1) t+1+time)
      (max (s.size+12+count c x (k+1) t) space) ∧
      Finished c epoch fb m q w x k t i s e dst time space := by
  obtain ⟨u,first,found,zero,test⟩ := search_runs limit compareTime s old ready root x (input.mono prior_) query atNode side e
  have start_ := search.bank_runs e first
  have cap := first.output_size
  have size : (u.extend e).size=u.size := rfl
  by_cases hit : order c x (k+1) t=.eq
  · rw [decide_eq_true hit] at test
    obtain ⟨z,call,heap⟩ := clearFull_runs found
    have branch := Routine.branch_runs (P:=clearFull.bank 16) (Q:=advance) test (clearFull.bank_runs e call)
    have both := Routine.seq_runs (port 46) start_ branch
    refine ⟨z.extend e,4*count c x (k+1) t+4,0,both.mono le_rfl (by omega),Or.inl ⟨hit,heap,?_⟩⟩
    rw [show (z.extend e).heap=s.heap from heap,inserted_hit root cached hit]
    obtain ⟨d,a,keep,away⟩ := ready.footprint
    exact ⟨First.reserve_ok old,⟨d,⟨a.hierarchy,a.links⟩,keep,away⟩,rfl,rfl,rfl⟩
  · rw [decide_eq_false hit] at test
    obtain ⟨v,post,b,q',call,entry⟩ := enter_runs s u old term unused (input.mono prior_) found zero hit
    have pos := (epoch_parameters large).1
    obtain ⟨z,time,space,up,done⟩ := upward_runs entry degree_ root cached prior_ input editable unused logical (by omega) e
    obtain ⟨dst,finish,eq⟩ := lift up
    have path := Routine.seq_runs (port 46) (enter.bank_runs e call) finish
    have branch := Routine.branch_runs (P:=clearFull.bank 16) (Q:=advance) test path
    have both := Routine.seq_runs (port 46) start_ branch
    exact ⟨dst,167+1+time+1,space,both.mono le_rfl (by omega),
      Or.inr ⟨v,post,b,q',time,by have room := call.output_size;omega,entry,eq.symm ▸ done,rfl⟩⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
