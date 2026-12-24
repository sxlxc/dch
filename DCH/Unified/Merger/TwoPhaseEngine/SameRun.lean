module
public import DCH.Unified.Merger.TwoPhaseEngine.EngineInputBridge
public import DCH.Machine.Call
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Replay
open SpineCore.Init
variable {t : State} {h f g k : Heap} {xs ys : List SiteData}

theorem output {r c : ℕ} {prog : Routine r c} {s u v : Store r c} {a b m n : ℕ}
    (one : prog.Runs s u a m) (two : prog.Runs s v b n) : u = v := by
  obtain ⟨x,left,run,_⟩ := one.call
  obtain ⟨y,right,go,_⟩ := two.call
  exact left.symm.trans ((congrArg prog.memory (run.unique go).1).trans right)

theorem main {x y : State} {a b : Refine.Scratch}
    (eq : Refine.packed x a = Refine.packed y b) : x = y := by
  apply (Store.mk.injEq ..).mpr
  have hp := congrArg Store.heap eq
  refine ⟨funext (fun i => ?_),hp⟩
  have reg := congrArg (fun z => z.reg (Refine.main i)) eq
  simpa [Refine.packed,Refine.main,Banks.left_reg] using reg

theorem frame (one : Split h g f) (two : Split h k f) : g = k := by
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ f
  · rw [Finmap.lookup_eq_none.mpr (fun p => one.sep i p m),
        Finmap.lookup_eq_none.mpr (fun p => two.sep i p m)]
  have a := swapSplit one
  have b := swapSplit two
  rw [←Finmap.lookup_union_right m,←a.eq,b.eq,Finmap.lookup_union_right m]

theorem stack (a : Refine.StackRows h xs) (b : Refine.StackRows h ys)
    (head : ptr xs = ptr ys) : xs.map SiteData.addr = ys.map SiteData.addr := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have eq := Word.ptr.inj (show Word.ptr x.addr = .ptr y.addr from head)
      obtain ⟨⟨_,p⟩,l⟩ := a
      obtain ⟨⟨_,q⟩,r⟩ := b
      rw [eq] at p
      have tail := congrArg (fun row : TieBookWrapper.Row => row 1) (Option.some.inj (p.symm.trans q))
      exact congrArg₂ List.cons eq (ih l r tail)

private def Next (h : Heap) (zs : List SiteData) :=
  ∀ pre w post, zs = pre ++ w::post → ∃ row, h.lookup w.addr = some row ∧
    row 8 = optPtr (post.head?.map SiteData.addr)

private theorem skip {z : SiteData} (steps : Next h (z::xs)) : Next h xs :=
  fun pre w post same => steps (z::pre) w post (congrArg (z :: ·) same)

private theorem next_eq (a : Next h xs) (b : Next h ys) (head : ptr xs = ptr ys) :
    xs.map SiteData.addr = ys.map SiteData.addr := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have eq := Word.ptr.inj (show Word.ptr x.addr = .ptr y.addr from head)
      obtain ⟨p,lp,nx⟩ := a [] x xs rfl
      obtain ⟨q,lq,ny⟩ := b [] y ys rfl
      rw [eq] at lp
      obtain rfl := Option.some.inj (lp.symm.trans lq)
      have tail : ptr xs = ptr ys := by simpa [ptr,front] using nx.symm.trans ny
      exact congrArg₂ List.cons eq (ih (skip a) (skip b) tail)

theorem spine (a : Links h xs) (b : Links h ys) (head : ptr xs = ptr ys) :
    xs.map SiteData.addr = ys.map SiteData.addr := by
  have go {zs} (steps : Links h zs) : Next h zs := by
    intro pre w post same
    obtain ⟨u,read,_,next⟩ := steps pre w post same
    exact ⟨u,read,next⟩
  exact next_eq (go a) (go b) head

end Replay

end DCH.Unified.Merger.TwoPhaseEngine
