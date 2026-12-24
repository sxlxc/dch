module

public import DCH.Unified.Merger.PhysMergerImpl.Release
public import DCH.Unified.Merger.PhysMergerImpl.Sources
public import DCH.Unified.Merger.PhysMergerImpl.ReplaceChain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

/-- A source occurrence and its separate tagged point record. -/
structure Site where
  addr : ℕ
  cache : ℕ
  point : Point
  node : ℕ
  leaf : ℕ

def front : List Site → Word
  | [] => .nil
  | a :: _ => .ptr a.addr

def addresses (xs : List Site) := xs.flatMap fun a => [a.addr,a.cache]

def fieldAt (h : Rows 10) (i : ℕ) (f : Fin 10) :=
  ((h.lookup i).getD (fun _ => .nil)) f

/-- The initial scan uses shell fields 5 and 6. Save both in the cache
before reusing them, so destruction can recover the exact original rows. -/
def save (v r : Row) := Function.update (Function.update v 3 (r 5)) 4 (r 6)

def resetCache (v : Row) := Function.update (Function.update v 3 .nil) 4 .nil

def resetRow (r v : Row) : Row :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update r 3 .nil) 4 .nil)
      5 (v 3)) 6 (v 4)) 7 .nil) 8 .nil) 9 .nil

def Recover (raw h : Rows 10) (a : Site) :=
  ∃ r v, h.lookup a.addr = some r ∧ h.lookup a.cache = some v ∧
    r 2 = .ptr a.cache ∧ raw.lookup a.addr = some (resetRow r v) ∧
    raw.lookup a.cache = some (resetCache v)

def Path (h : Rows 10) : List Site → Prop
  | [] => True
  | a :: xs => fieldAt h a.addr 1 = front xs ∧ Path h xs

def TwinAt (h : Rows 10) (a : Site) (ys : List Site) :=
  (fieldAt h a.addr 4 = .nil ∧ a.point ∉ ys.map Site.point) ∨
    ∃ b ∈ ys, b.point = a.point ∧ fieldAt h a.addr 4 = .ptr b.addr

def DLL (h : Rows 10) (prev next : Fin 10) : Word → List ℕ → Prop
  | _, [] => True
  | w, i::is => fieldAt h i prev = w ∧ fieldAt h i next = Search.front is ∧
      DLL h prev next (.ptr i) is

def Inside (h : Rows 10) (w : Word) := w = .nil ∨ ∃ j ∈ h.keys, w = .ptr j

structure Overlay (raw h : Rows 10) (xs : List Site) : Prop where
  keys : h.keys = raw.keys
  unique : (addresses xs).Nodup
  back : ∀ a ∈ xs, Recover raw h a
  outside : ∀ i, i ∉ addresses xs → h.lookup i = raw.lookup i
  safe : ∀ a ∈ xs, ∀ f : Fin 10, 3 ≤ f.val → Inside h (fieldAt h a.addr f)

variable {raw h : Rows 10} {xs : List Site} {a : Site}

theorem at_read {i : ℕ} {r : Row} (lk : h.lookup i = some r) (f : Fin 10) :
    fieldAt h i f = r f := by simp [fieldAt,lk]

theorem Overlay.low (o : Overlay raw h xs) {i : ℕ} {r : Row}
    (lk : raw.lookup i = some r) :
    ∃ v, h.lookup i = some v ∧ ∀ f : Fin 10, f.val < 3 → v f = r f := by
  by_cases m : i ∈ addresses xs
  · obtain ⟨x,hx,hit⟩ := List.mem_flatMap.mp m
    obtain ⟨u,v,lu,lv,_,ru,rv⟩ := o.back x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · obtain rfl := Option.some.inj (lk.symm.trans ru)
      exact ⟨u,lu,by intro f hf;fin_cases f <;> first | rfl | simp at hf⟩
    obtain rfl := Option.some.inj (lk.symm.trans rv)
    exact ⟨v,lv,by intro f hf;fin_cases f <;> first | rfl | simp at hf⟩
  exact ⟨r,(o.outside _ m).trans lk,fun _ _ => rfl⟩

theorem Overlay.sealed {d : Directory} {I : Inputs} (o : Overlay raw h xs)
    (old : Sealed d I raw) : Sealed d I h := by
  intro i r lk f j ptr
  have sub (m : j ∈ raw.keys ∨ ∃ p ∈ I.points, j = d.base p) :
      j ∈ h.keys ∨ ∃ p ∈ I.points, j = d.base p := by rw [o.keys];exact m
  by_cases m : i ∈ addresses xs
  · obtain ⟨x,hx,hit⟩ := List.mem_flatMap.mp m
    obtain ⟨u,v,lu,lv,_,ru,rv⟩ := o.back x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · obtain rfl := Option.some.inj (lk.symm.trans lu)
      by_cases hf : 3 ≤ f.val
      · have w := o.safe x hx f hf
        rw [at_read lk,ptr] at w
        rcases w with e | ⟨k,hit,e⟩
        · contradiction
        exact .inl ((Word.ptr.inj e).symm ▸ hit)
      exact sub (old _ _ ru f j (by fin_cases f <;> first | exact ptr | simp at hf))
    obtain rfl := Option.some.inj (lk.symm.trans lv)
    by_cases e : f = 3 ∨ f = 4
    · rcases e with rfl|rfl
      · exact sub (old _ _ ru 5 j ptr)
      exact sub (old _ _ ru 6 j ptr)
    exact sub (old _ _ rv f j (by fin_cases f <;> first | exact ptr | simp at e))
  exact sub (old _ _ ((o.outside _ m).symm.trans lk) f j ptr)

end DCH.Unified.Merger.DirectLinks
