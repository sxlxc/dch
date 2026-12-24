module
public import DCH.Unified.Merger.DisjointCore.BuildSearch
public import DCH.Unified.Merger.TieBookWrapper.Frames
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

namespace InitLane
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Mem Micro Code Split bit)
open FingerTree24Mut (Step)
open PerturbCmp
open CertRefine.PerturbBridge (guardPt wrap)
variable {d : Directory} {b : Bool} {a f h : Heap} {vs : List Loc} {s : Mem}

def first (xs : List Loc) := front (xs.map Loc.addr)

def blank (v : Loc) (p n : Word) : Row :=
  ![optPtr v.base,n,.ptr v.cache,p,bit v.side,.nil,.nil,.nil,.nil,.nil]

def baseOf (d : Directory) (z : TaggedPoint) : Option ℕ :=
  match z.tag with
  | .boundary _ => none
  | _ => some (d.base z.pt)

/-- Construction advances in packet order. The list starts at the current tail. -/
inductive Back (d : Directory) (b : Bool) : Heap → Word → List Loc → Prop
  | nil (w) : Back d b ∅ w []
  | add {h : Heap} {w : Word} {v : Loc} {vs : List Loc}
      (earlier : Back d b h (.ptr v.addr) vs)
      (cache : v.cache ∉ h) (fresh : v.addr ∉ h.insert v.cache (cacheRow v))
      (side : v.side = b) (base : v.base = baseOf d v.point)
      (clean : v.incident = none ∧ v.shortcut = none) :
      Back d b ((h.insert v.cache (cacheRow v)).insert v.addr (blank v (first vs) w)) w (v::vs)

variable {w : Word}

theorem Back.names (part : Back d b h w vs) :
    (vs.map Loc.addr).Nodup ∧ ∀ i ∈ vs.map Loc.addr, i ∈ h := by
  induction part with
  | nil => simp
  | @add h w v vs _ _ fresh _ _ _ ih =>
    obtain ⟨nd,mem⟩ := ih
    refine ⟨List.nodup_cons.mpr ⟨fun m => fresh (Finmap.mem_insert.mpr (.inr (mem _ m))),nd⟩,?_⟩
    intro i m
    exact Finmap.mem_insert.mpr ((List.mem_cons.mp m).imp_right fun k =>
      Finmap.mem_insert.mpr (.inr (mem _ k)))

theorem Back.read (part : Back d b h w vs) {g : Heap}
    (sub : SymbolicCreate.HeapSub h g) (tail : List Loc)
    (n : w = first tail) (ready : Prepared g tail) : Prepared g (vs.reverse ++ tail) := by
  induction part generalizing tail with
  | nil => exact ready
  | @add h w v vs _ fr fresh _ _ _ ih =>
    have ne : v.cache ≠ v.addr := by
      intro eq
      exact fresh (Finmap.mem_insert.mpr (.inl eq.symm))
    have read := sub v.addr _ (Finmap.lookup_insert _)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ih ?_ _ rfl ⟨sub _ _ ((Finmap.lookup_insert_of_ne _ ne).trans
      (Finmap.lookup_insert _)),⟨_,read,n,rfl⟩,ready⟩
    intro i r lk
    have m := Finmap.mem_of_lookup_eq_some lk
    have e : i ≠ v.addr := fun e => fresh (Finmap.mem_insert.mpr (.inr (e ▸ m)))
    have k : i ≠ v.cache := fun e => fr (e ▸ m)
    exact sub _ _ ((Finmap.lookup_insert_of_ne _ e).trans
      ((Finmap.lookup_insert_of_ne _ k).trans lk))

theorem Back.ready (part : Back d b a .nil vs) (split : Split h a f) :
    Prepared h vs.reverse := by
  simpa using part.read (g:=h) (fun _ _ => split.read) [] rfl trivial

theorem write_next (v : Loc) (p n w : Word) :
    Function.update (blank v p n) 1 w = blank v p w := by
  funext i
  fin_cases i <;> rfl

end InitLane

end DCH.Unified.Merger.DisjointCore
