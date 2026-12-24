module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontRelease
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ForwardLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Mixed
open FingerTree24Mut (Step)
open Fusion

def opened (n : ℕ) := if n % 4 < 2 then n else n-2

def mode : List ℕ → Step R_tp 10
  | [] => .skip
  | n :: ns => .seq (.const n (slot (arg 1)))
      (.ifEq (port 6) (slot (arg 1))
        (.seq (.const (opened n+2 : ℕ) (slot (arg 1))) (.const (opened n) (slot (arg 4))))
        (mode ns))

def setup : Step R_tp 10 := .seq (.read (port 0) 6 (port 6)) (mode (List.range 16))

def putFlags (s : State) (c o : Word) := (s.put (slot (arg 1)) c).put (slot (arg 4)) o

def current (s : State) (z : SiteData) :=
  putFlags (s.put (port 6) z.flags) {z with closed := true}.flags {z with closed := false}.flags

private theorem overwrite (s : State) (i : Fin R_tp) (x y : Word) :
    (s.put i x).put i y = s.put i y := by simp [Store.put]

private theorem mode_exec {s : State} {n : ℕ} (h : s.reg (port 6) = .scalar n)
    {ns : List ℕ} (mem : n ∈ ns) :
    (mode ns).exec s = some (putFlags s (.scalar (opened n+2 : ℕ)) (.scalar (opened n))) := by
  induction ns generalizing s with
  | nil => cases mem
  | cons a ns ih =>
    let t := s.put (slot (arg 1)) (.scalar a)
    have flag : t.reg (port 6) = .scalar n := by simp [t,Store.put,(apart _ _).symm,h]
    have test : t.reg (slot (arg 1)) = .scalar a := Function.update_self ..
    rw [mode,Step.exec,Step.exec,Option.bind_some]
    by_cases eq : n = a
    · subst a
      rw [Step.exec,ite_eq_left (flag.trans test.symm)]
      simp only [Step.exec,Option.bind_some,putFlags,overwrite]
    have ne : t.reg (port 6) ≠ t.reg (slot (arg 1)) := by rw [flag,test];simp [eq]
    rw [Step.exec,ite_eq_right ne,ih flag ((List.mem_cons.mp mem).resolve_left eq)]
    simp only [putFlags,t,overwrite]

private theorem code (z : SiteData) :
    ∃ n ∈ List.range 16, z.flags = .scalar n ∧
      {z with closed := true}.flags = .scalar (opened n+2 : ℕ) ∧
      {z with closed := false}.flags = .scalar (opened n) := by
  refine ⟨z.polarity.toNat + 2*z.closed.toNat + 4*z.leftUsed.toNat + 8*z.rightUsed.toNat,?_,rfl,?_⟩
  all_goals
    simp only [List.mem_range,SiteData.flags]
    generalize z.polarity = p; generalize z.closed = c
    generalize z.leftUsed = l; generalize z.rightUsed = r
    cases p <;> cases c <;> cases l <;> cases r <;> first | decide | exact ⟨rfl,rfl⟩

variable {s : State} {z : SiteData} {p q l r w : Word}

theorem setup_runs (head : s.reg (port 0) = .ptr z.addr)
    (row : s.heap.lookup z.addr = some (siteRow z p q l r w)) :
    (setup.toRoutine (port 27)).Runs s (current s z) 53 s.size := by
  obtain ⟨n,m,val,closed,open_⟩ := code z
  have ev : setup.exec s = some (current s z) := by
    simp only [setup,Step.exec,head,row]
    change (mode _).exec (s.put (port 6) z.flags) = _
    rw [current,closed,open_]
    exact mode_exec (by simp [Store.put,val]) m
  exact (Step.sound _ _ ev).1.mono (by decide) (by change s.size + 0 ≤ s.size;omega)

theorem current_saved (s : State) (z : SiteData) (i : Fin R_core)
    (a : i ≠ arg 1) (b : i ≠ arg 4) : saved (current s z) i = saved s i := by
  simp only [current,putFlags,reg_saved,Store.put,Function.update_of_ne (apart _ _),
    Function.update_of_ne (slots_ne (fun h => a (Fin.ext h))),
    Function.update_of_ne (slots_ne (fun h => b (Fin.ext h)))]

end Mixed

end DCH.Unified.Merger.TwoPhaseEngine
