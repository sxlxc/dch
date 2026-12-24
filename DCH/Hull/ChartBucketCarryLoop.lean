module

public import DCH.Hull.ChartBucketCarryPrice
import Mathlib.Tactic

/-! The same finite loop handles an arbitrary number of split
ancestors. It terminates at the first fitting store or when the root
itself splits. There is no recursive sequence of supplied event logs. -/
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

variable {journal : Rows 6} {c : Config} {fb : Row} {x : Leaf} {base a k j d height : ℕ} {z : Tier k}
    {w : Word} {q h : Rows 6} {t : Tier height} {s : State}

theorem loop_runs (path : Trail c fb journal x base a k z j d w q height t)
    (sep : Anchor.Together h q s.heap) (journal_ : Kept (Arena.project journal) (Arena.project h))
    (supply : Supply c fb base h s.reg d j k (growth c x base j k z))
    (anchor : Anchor.Held a h) (reg : Anchor.Free a s.reg)
    (pos : 0<degree c.exponent) (arg : s.reg 26=.scalar ((degree c.exponent:ℕ):ℝ))
    (cursor : s.reg 28=w) (guard_ : test.target s=some (decide (w≠.nil))) :
    let budget := cost c x base base height t-cost c x base j k z
    ∃u,loop.Runs s u (60000*budget+1) (s.size+64*budget) ∧ Stopped c fb x base a u height t := by
  induction path generalizing s h with
  | @root k z d =>
    rw [show decide (Word.nil≠Word.nil)=false by decide] at guard_
    refine ⟨s,(Routine.while_done (reg:=62) (body:=body) guard_).mono (by omega) (by omega),
      guard_,Or.inr ⟨d,?_⟩⟩
    rw [no_frame sep]
    exact supply
  | @up k z j d result f p q w tail height t level high avoid divide rest ih =>
    obtain ⟨local_,host⟩ := fuse sep divide
    have live := join anchor avoid
    have price := rest.le
    have charge : cost c x base z.1 k (child c x k z)+z.2.arity+1≤cost c x base j (k+1) z := by
      obtain ⟨_,_,_,_,_,eq,_⟩ := supply
      exact level.charge eq j
    have ptr : w≠.nil := by
      obtain ⟨_,_,rfl,_⟩ := level.header
      simp
    rw [decide_eq_true ptr] at guard_
    let start : State := ⟨s.reg,h∪f⟩
    have current : Level c fb x base f journal (start.reg 28) tail d result k z := cursor ▸ level
    obtain ⟨v,run,reply,saved⟩ := level_runs (s:=start) current local_ journal_ supply pos rest.bound arg
    have retained : Kept (Arena.project journal) (Arena.project v.heap) :=
      fun i row hit => saved _ _ (journal_ i row hit)
    rw [←growth_succ] at reply
    obtain ⟨heap,exec,after,regs,safe⟩ := Anchor.runs run rest.high reg live host
    let next_ : State := ⟨v.reg,heap⟩
    have step : body.Runs s next_ (fee z.2.arity) (s.size+space z.2.arity) := by
      have eq : s.size=start.size+p.keys.card := host.card
      rw [eq,show start.size+p.keys.card+space z.2.arity=start.size+space z.2.arity+p.keys.card by omega]
      exact exec
    have size := step.output_size
    rcases reply with ⟨done,one⟩|⟨done,pair⟩
    · have stop : test.target next_=some false := done.guard_
      have finished : Stopped c fb x base a next_ height t := by
        refine ⟨stop,Or.inl ⟨k+1,z,j,result,v.heap,p,journal,?_,after,retained,safe,regs,one⟩⟩
        rw [show next_.reg 28=tail from done.next]
        exact rest
      have walk := Routine.while_step guard_ step (Routine.while_done (reg:=62) (body:=body) stop)
      refine ⟨next_,walk.mono ?_ ?_,finished⟩
      · unfold fee work;omega
      · unfold space at *;omega
    · obtain ⟨u,tailRun,finished⟩ := ih (s:=next_) after retained pair safe regs done.degree done.next done.guard_
      have walk := Routine.while_step guard_ step tailRun
      refine ⟨u,walk.mono ?_ ?_,finished⟩
      · unfold fee work;omega
      · unfold space at *;omega

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
