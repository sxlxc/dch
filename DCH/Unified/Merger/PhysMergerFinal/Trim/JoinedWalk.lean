module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.JoinedOpen
import Mathlib.Tactic

/-! Delete from the near tree. Once it is empty, a single finger swap
exposes the far tree without copying any payload records. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep)
open SplitterFast
open Splitter.Full (Side protect overlay protect_runs flip_runs)
open scoped Classical

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f : Rows}
  {es : Entries} {c : ProtectedColoring es.length}
open DisjointCoreTwoPhase (traversal)

variable {x : ℝ × Word} {l r : Entries} {back : Bool} {far credit : ℕ}

def turn : ClosedTree.Program := branch 0 27 flipCode (liftCode (.skip _ _))
def save : List (Fin 32) := [7,8,9,27]
def pop (back : Bool) := seq turn (protect (walkDelete back) save)

theorem turn_runs (u : Two s back (x :: es) far credit f) :
    ∃ t l r p q a b, Run turn s t 24 s.size ∧ t.size = s.size ∧
      es = l ++ r ∧ (r.length = far ∨ r.length = 0) ∧
      credit = walkReserve (traversal back (x :: l)) p + walkReserve (traversal back r) q ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) (traversal back (x :: l)) p a ∧
      Rep (t.reg 7) (t.reg 8) (t.reg 9) (traversal back r) q b ∧
      Split t.heap a (b ∪ f) ∧ b.Disjoint f ∧ t.reg 27 = .nil := by
  obtain ⟨l,r,p,q,a,b,eq,len,price,first,last,sp,dis,nil⟩ := u
  cases l with
  | nil =>
    rw [List.nil_append] at eq
    subst r
    obtain ⟨t,go,k⟩ := flip_runs s
    have swap : s.reg 0 = s.reg 27 := ((root_nil first).1.mpr (by cases back <;> rfl)).trans nil.symm
    obtain ⟨hp,sep,df⟩ := Full.flipHeap sp.eq sp.sep dis
    refine ⟨t,es,[],q,p,b,a,(Run.yes swap (lifted go)).mono le_rfl (max_le le_rfl le_rfl),
      congrArg (fun h : Rows => h.keys.card) k.heap,(List.append_nil _).symm,.inr rfl,
      price.trans (Nat.add_comm ..),?_,?_,⟨k.heap.trans hp,sep⟩,df,(k.keep 27 (by decide)).trans nil⟩
    · rw [k.root,k.left,k.right];exact last
    rw [k.back,k.first,k.last];exact first
  | cons v l =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    have ne : s.reg 0 ≠ s.reg 27 := by
      rw [nil]
      exact mt (root_nil first).1.mp (by cases back <;> simp [traversal])
    exact ⟨s,l,r,p,q,a,b,(Run.no ne (lifted (Routine.skip_runs s))).mono
      (by decide) (max_le le_rfl le_rfl),rfl,rfl,.inl len,price,first,last,sp,dis,nil⟩

theorem pop_runs (u : Two s back (x::es) far credit f) :
    ∃ t far' value k, Run (pop back) s t k s.size ∧
      Two t back es far' value f ∧ (far' = far ∨ far' = 0) ∧ t.reg 30 = x.2 ∧
      k + coreOracleCost + 23 + value ≤ credit := by
  obtain ⟨t,l,r,p,q,a,b,go,size,rfl,len,price,first,last,sp,dis,nil⟩ := turn_runs u
  have ne : traversal back (x::l) ≠ [] := by cases back <;> simp [traversal]
  obtain ⟨v,j,h,k,run,part,rep,_,val,paid⟩ := walkDelete_runs back ne first sp
  have rem : remainder back (traversal back (x::l)) = traversal back l := by
    cases back <;> simp [traversal,remainder]
  have rm : removed back (traversal back (x::l)) = some x := by
    cases back <;> simp [traversal,removed]
  rw [rem] at rep paid
  rw [rm] at val
  refine ⟨_,r.length,walkReserve (traversal back l) j + walkReserve (traversal back r) q,_,
    (go.seq (protect_runs save (by decide) run)).mono le_rfl (max_le le_rfl size.le),
    ⟨l,r,j,q,h,b,rfl,rfl,rfl,?_,?_,part,dis,?_⟩,len,?_,?_⟩
  · simpa +decide [overlay,save] using rep
  · simpa +decide [overlay,save] using last
  · simpa +decide [overlay,save] using nil
  · simpa +decide [overlay,save] using val
  rw [show save.length = 4 from rfl]
  omega

open DisjointCoreTwoPhase (State Machine port saved low lift_runs)
open ColumnRay (high laneReg)

def walk (back : Bool) : Machine :=
  repeatWhileNeq (port 30) (high 6) (port 27) ((pop back).bank R_core)

theorem step_runs {s : State} (u : Two (low s) back (x::es) far credit f) :
    ∃ t far' value k, ((pop back).bank R_core).Runs s t k s.size ∧
      Two (low t) back es far' value f ∧ (far' = far ∨ far' = 0) ∧
      saved t = saved s ∧ t.reg (port 30) = x.2 ∧
      k + coreOracleCost + 23 + value ≤ credit := by
  obtain ⟨t,m,v,k,run,rep,far',val,cost⟩ := pop_runs u
  obtain ⟨r,call,eq,keep⟩ := lift_runs run
  refine ⟨r,m,v,k,call,eq.symm ▸ rep,far',keep,?_,cost⟩
  change (low r).reg 30 = _
  rw [eq,val]

theorem walk_runs {s : State} {pre : Entries}
    (u : Two (low s) back (pre ++ x::es) far credit f)
    (target : s.reg (high 6) = x.2) (start : s.reg (port 30) ≠ x.2)
    (first : ∀ y ∈ pre, y.2 ≠ x.2) :
    ∃ t far' value k, (walk back).Runs s t k s.size ∧
      Two (low t) back es far' value f ∧ (far' = far ∨ far' = 0) ∧
      saved t = saved s ∧ k + coreOracleCost * (pre.length+1) + value ≤ credit := by
  induction pre generalizing s far credit with
  | nil =>
    obtain ⟨t,m,v,k,go,rep,len,keep,val,paid⟩ := step_runs u
    have ne : s.reg (port 30) ≠ s.reg (high 6) := by rwa [target]
    have eq : t.reg (high 6) = s.reg (high 6) := congrFun keep (laneReg 6)
    have stop : t.reg (port 30) = t.reg (high 6) := by rw [eq,target,val]
    exact ⟨t,m,v,_,(whileNeq_step ne go (whileNeq_done stop)).mono le_rfl
      (by have := go.output_size;omega),rep,len,keep,by simp;omega⟩
  | cons y pre ih =>
    obtain ⟨t,m,v,k,go,rep,len,keep,val,paid⟩ := step_runs u
    have ne : s.reg (port 30) ≠ s.reg (high 6) := by rwa [target]
    have eq : t.reg (high 6) = s.reg (high 6) := congrFun keep (laneReg 6)
    obtain ⟨r,m',v',k',run,pair,far',bank,cost⟩ := ih rep (eq.trans target)
      (by rw [val]; exact first _ List.mem_cons_self) (fun _ h => first _ (.tail _ h))
    refine ⟨r,m',v',_,(whileNeq_step ne go run).mono le_rfl
      (by have := go.output_size;omega),pair,by omega,bank.trans keep,?_⟩
    rw [List.length_cons,Nat.mul_succ]
    omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
