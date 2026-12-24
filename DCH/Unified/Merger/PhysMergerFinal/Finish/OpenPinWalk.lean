module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinOne
import Mathlib.Tactic

/-! A fixed-length walk tests for either of two obsolete site pointers in each cache. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace OpenPin
open PinUndo PinCourse DisjointCoreBack.Hull GraphRows
open FingerTree24Mut (Step)

variable {x : Data} {h g k u f : Heap} {v : Loc} {vs : List Loc}
  {i : ℕ} {row : Row} {east : Bool} {m : Bank} {a b p : Word}


theorem same (x : Data) (h : Heap) : PinsOnly x h h :=
  ⟨rfl,fun _ _ rd => ⟨_,rd,fun _ _ => rfl⟩,fun _ _ => rfl⟩

theorem more (old : PinsOnly x h g) (new_ : PinsOnly x g k) : PinsOnly x h k := by
  refine ⟨new_.keys.trans old.keys,?_,fun i mi => (new_.off i mi).trans (old.off i mi)⟩
  intro i r lk
  obtain ⟨_,read,eq⟩ := new_.same i r lk
  obtain ⟨_,before,prior⟩ := old.same i _ read
  exact ⟨_,before,fun j n => (prior _ n).trans (eq _ n)⟩

structure Route (x : Data) (h : Heap) (east : Bool) (vs : List Loc) : Prop where
  live : ∀ v ∈ vs, v.cache ∈ x.all.map Loc.cache ∧ v.cache ∈ h
  path : ∀ {g u f}, PinsOnly x h g → Split u g f → Path u east vs

theorem Route.later (r : Route x h east vs) (new_ : PinsOnly x h g) :
    Route x g east vs := by
  refine ⟨fun v mv => ⟨(r.live _ mv).1,?_⟩,fun step sp => r.path (more new_ step) sp⟩
  rw [←Finmap.mem_keys,new_.keys,Finmap.mem_keys]
  exact (r.live _ mv).2

def sweep (east : Bool) : ℕ → Inst
  | 0 => .skip
  | n+1 => .ifEq 1 0 .skip (.seq (visit east) (sweep east n))

theorem sweep_size (east : Bool) (n : ℕ) :
    (sweep east n).cost ≤ 23*n ∧ (sweep east n).allocs = 0 := by
  have cost : (visit east).cost ≤ 21 := by cases east <;> decide
  have alloc : (visit east).allocs = 0 := by cases east <;> decide
  induction n with
  | zero => simp [sweep,Step.cost,Step.allocs]
  | succ n ih =>
    simp only [sweep,Step.cost,Step.allocs,ih.2,alloc]
    omega

def applyAll (vs : List Loc) (a b : Word) (h : Heap) : Heap :=
  vs.foldl (fun g v => next v a b g) h

theorem pins (m : Route x h east vs) (n : ℕ) : PinsOnly x h (applyAll (vs.take n) a b h) := by
  induction n generalizing vs h with
  | zero => exact same _ _
  | succ n ih =>
    cases vs with
    | nil => exact same _ _
    | cons v vs =>
      obtain ⟨hit,live⟩ := m.live _ List.mem_cons_self
      obtain ⟨r,rd⟩ := Finmap.mem_iff.mp live
      have one := next_pins (a:=a) (b:=b) rd hit
      have tail := m.later one
      have rt : Route x (next v a b h) east vs :=
        ⟨fun _ p => tail.live _ (.tail _ p),fun j sp => (tail.path j sp).tail⟩
      exact more one (ih rt)

theorem sweep_exec (n : ℕ) (r : Route x h east vs) (sp : Split m.heap h f)
    (nil : m.reg 0 = .nil) (cur : m.reg 1 = Ends.first vs)
    (left : m.reg (first east) = a) (right : m.reg (second east) = b) :
    ∃ t, (sweep east n).exec m = some t ∧
      Split t.heap (applyAll (vs.take n) a b h) f ∧ SteadyRegs m.reg t.reg := by
  induction n generalizing vs h m with
  | zero => exact ⟨_,rfl,sp,fun _ _ => rfl⟩
  | succ n ih =>
    cases vs with
    | nil =>
      change m.reg 1 = .nil at cur
      exact ⟨m,by simp [sweep,Step.exec,cur,nil],sp,fun _ _ => rfl⟩
    | cons v vs =>
      change m.reg 1 = .ptr v.addr at cur
      obtain ⟨hit,live⟩ := r.live _ List.mem_cons_self
      obtain ⟨row,rd⟩ := Finmap.mem_iff.mp live
      obtain ⟨lk,move⟩ := r.path (same _ _) sp [] v vs rfl
      obtain ⟨t,go,eq,next_,held⟩ := visit_runs nil cur left right lk move (sp.read rd)
      have one := next_pins (a:=a) (b:=b) rd hit
      have tail := r.later one
      have rt : Route x (next v a b h) east vs :=
        ⟨fun _ p => tail.live _ (.tail _ p),fun j sp => (tail.path j sp).tail⟩
      have cut : Split t.heap (next v a b h) f := by rw [eq];exact next_frame sp rd
      obtain ⟨z,run,sep,preserved⟩ := ih rt cut ((held 0 (by decide)).trans nil)
        next_ ((held _ (by cases east <;> decide)).trans left)
          ((held _ (by cases east <;> decide)).trans right)
      refine ⟨z,?_,sep,fun i n => (preserved i n).trans (held i n)⟩
      simp only [sweep,Step.exec,cur,nil,reduceCtorEq,ite_false,go,Option.bind_some,run]

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish
