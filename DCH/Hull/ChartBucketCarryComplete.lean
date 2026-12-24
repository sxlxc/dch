module

public import DCH.Hull.ChartBucketCarryExecute
import Mathlib.Tactic

/-! One endpoint from the published search ports through the last
structural split. The machine creates its raw log internally, charges
every visited page to this key's symbolic time, and frees the hidden
barrier. The later registry and split cascade have not run yet. -/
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

open Registry.Native (fresh)
open BucketMemory.Native.Historical (SideAt)
local notation "p" => NavigationRoute.port

variable {c : Config} {epoch : Epoch} {fb : Row} {x : Leaf}
    {q source : Rows 6} {k i N M : ℕ} {t : Tier (k+1)}
    {m : Fleet} {s : Full} {side : Word}

theorem changed_eq (root : epoch.tree.root=.live (k+1) t) (c : Config) (x : Leaf) :
    (Split.changed c epoch x).events=(growth c x epoch.tree.fresh epoch.tree.fresh (k+1) t).events := by
  unfold Split.changed growth grow
  simp only [Sentinels.Symbolic.put,root]

theorem cost_le (root : epoch.tree.root=.live (k+1) t) (c : Config) (x : Leaf) :
    cost c x epoch.tree.fresh epoch.tree.fresh (k+1) t≤keyTime c epoch x := by
  unfold keyTime cost grow
  simp only [Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,root]
  split <;> omega

def budget (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  (factor N+60000)*keyTime c epoch x+base+M+230
def room (c : Config) (epoch : Epoch) (x : Leaf) := 13+65*keyTime c epoch x

theorem charge (root : epoch.tree.root=.live (k+1) t) (c : Config) (x : Leaf) (N M) :
    bill N M c x epoch.tree.fresh (k+1) t+4≤budget N M c epoch x ∧
      1+peak c x epoch.tree.fresh (k+1) t≤room c epoch x := by
  have descent_ := expense_le (c:=c) N x root
  have num := count_le (c:=c) x root
  have grow_ := cost_le root c x
  unfold bill peak total extra searchTime price budget room
  rw [Nat.add_mul (factor N)]
  omega

def Outcome (c : Config) (fb : Row) (epoch : Epoch) (q : Rows 6) (m : Fleet) (side : Word)
    (x : Leaf) (k : ℕ) (t : Tier (k+1)) (s : Full) (dst : Machine) :=
  (order c x (k+1) t=.eq ∧ dst.heap=s.heap ∧ Archive c dst.heap m (Split.inserted c epoch x) q fb ∧
    Stream.Stable c dst.heap m (Split.inserted c epoch x) fb side ∧
    c.potential m (Split.inserted c epoch x)=c.potential m epoch) ∨
  (order c x (k+1) t≠.eq ∧ ∃v : Wide,Stopped c fb x epoch.tree.fresh (fresh s.heap)
    (RegisterMap.gather assign v) (k+1) t ∧ dst.heap=v.heap.erase (fresh s.heap) ∧
    ∃page ptr,Agree c epoch.tree.fresh page ∧
      Split.Log.Raw page c.tag dst.heap fb (dst.reg logPort) ptr (Split.changed c epoch x).events)

theorem execute_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Archive c s.heap m epoch q fb) (ready : Stream.Stable c s.heap m epoch fb side)
    (root : epoch.tree.root=.live (k+1) t) (cached : Cached epoch.tree.extents (k+1) t)
    (term : Terms c s.heap fb (k+1) t) (unused : ¬c.active (epoch.tree.fresh+1))
    (logical : Packet.Current c epoch) (pos : 0<degree c.exponent)
    (prior_ : Preserves source q) (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : s.reg (p 22)=.ptr i) (atNode : s.reg (p 20)=c.root) (link : s.reg (p 21)=side)
    (degree_ : s.reg (p 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (access : Accessible c fb source epoch.tree.fresh s.heap x k t)
    (safe : Unlinked (fresh s.heap) s.heap) (reg : Anchor.Free (fresh s.heap) s.reg)
    (e : Fin 16→Word) (extra_ : Anchor.Free (fresh s.heap) e)
    (w : Fin 2→Word) (free : Anchor.Free (fresh s.heap) w) (a : Fin 1→Word) :
    ∃dst,execute.Runs ((bank s e w).extend a) dst (budget N M c epoch x) (s.size+room c epoch x) ∧
      Outcome c fb epoch q m side x k t s dst := by
  have prior := guarded_preserves s
  have live := guarded_held safe
  have young (j) (mem : j∈s.heap.keys) : j<fresh s.heap := Finset.le_sup (f:=Nat.succ) mem
  obtain ⟨v,run,out⟩ := program_runs (s:=guarded s) limit compareTime (LeafPage.lift_archive old prior)
    (Split.Log.extended ready prior) root cached (terms_mono term prior) unused logical pos prior_ input query
    atNode link degree_ access prior young live reg e extra_ w free
  have clean : Anchor.Free (fresh s.heap) (bank (guarded s) e w).reg :=
    safe_extend (s:=(guarded s).extend e) (safe_extend (s:=guarded s) reg extra_) free
  obtain ⟨free_,held⟩ := safe_call run clean live
  obtain ⟨dst,exec,heap,port_⟩ := barrier_runs s e w a run held
  obtain ⟨cost_,bound⟩ := charge root c x N M
  have sz : (guarded s).size=s.size+1 := by
    unfold guarded PointerMachine.Store.size
    simp only [Registry.Native.addKey,Finset.card_insert_of_notMem (Registry.Native.fresh_free s.heap)]
  refine ⟨dst,exec.mono cost_ (by rw [sz];omega),?_⟩
  rcases out with ⟨hit,eq⟩|⟨miss,finish⟩
  · rw [eq,unguarded] at heap
    refine Or.inl ⟨hit,heap,?_⟩
    rw [heap,inserted_hit root cached hit]
    obtain ⟨d,published,keep,away⟩ := ready.footprint
    exact ⟨First.reserve_ok old,⟨d,⟨published.hierarchy,published.links⟩,keep,away⟩,rfl⟩
  · obtain ⟨page,ptr,agree,raw⟩ := finish.log
    refine Or.inr ⟨miss,v,finish,heap,page,ptr,agree,?_⟩
    rw [heap,port_,changed_eq root]
    exact keep_log held (free_ _) raw

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
