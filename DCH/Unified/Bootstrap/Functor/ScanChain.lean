module

public import DCH.Unified.Bootstrap.Functor.AddRuns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


open JoinDelete.Physical (Directory)

inductive ScanChain (d : Directory) (m : Rows 12) :
    Word → Word → Word → List Point → List ℕ → Prop where
  | nil {prev} : ScanChain d m prev .nil prev [] []
  | cons {prev i row p ps is last}
      (read : m.lookup i = some row) (ticket : row 0 = .ptr (d.base p)) (back : row 2 = prev)
      (next : ScanChain d m (.ptr i) (row 1) last ps is) :
      ScanChain d m prev (.ptr i) last (p :: ps) (i :: is)

variable {d : Directory} {m m' clean ts : Rows 12} {prev first last : Word}
  {ps : List Point} {is : List ℕ}

theorem scan_chain (path : LivePath12 d m ts prev first last ps is clean) :
    ScanChain d m prev first last ps is := by
  induction path with
  | nil => exact .nil
  | cons rd ticket back _ _ _ _ _ ih => exact .cons rd ticket back ih

theorem ScanChain.info (h : ScanChain d m prev first last ps is) :
    first = Arena.front is .nil ∧ last = Arena.front is.reverse prev ∧ ps.length = is.length := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | @cons _ i _ _ ps is _ _ _ _ _ ih =>
    refine ⟨rfl, ?_, congrArg Nat.succ ih.2.2⟩
    rw [ih.2.1, List.reverse_cons]
    cases is.reverse <;> rfl

theorem ScanChain.move (h : ScanChain d m prev first last ps is)
    (same : ∀ i ∈ is, m'.lookup i = m.lookup i) :
    ScanChain d m' prev first last ps is := by
  induction h with
  | nil => exact .nil
  | cons rd ticket back _ ih =>
    exact .cons ((same _ List.mem_cons_self).trans rd) ticket back (ih (fun i hi => same i (.tail _ hi)))

def NoStrays (d : Directory) (ts : Rows 12) (ps : List Point) :=
  ∀ i r, ts.lookup i = some r → i ∉ ps.map d.base → ClearMark r

def ScanPointers (d : Directory) (ts : Rows 12) (ps : List Point) (is : List ℕ) :=
  ∀ p i, (p, i) ∈ ps.zip is → ∃ r, ts.lookup (d.base p) = some r ∧
    r 0 = .scalar p.1 ∧ r 1 = .scalar p.2 ∧ r 9 = .ptr i

theorem ScanChain.realize (h : ScanChain d m prev first last ps is)
    (nd : (ps.map d.base).Nodup) (clear : NoStrays d ts ps)
    (points : ScanPointers d ts ps is) :
    ∃ clean, LivePath12 d m ts prev first last ps is clean ∧ BlankMarks clean := by
  induction h generalizing ts with
  | nil => exact ⟨_, .nil, fun i r read => clear i r read (by simp)⟩
  | @cons prev i row p ps is last read ticket back tail ih =>
    obtain ⟨base, rd, hx, hy, ptr⟩ := points p i List.mem_cons_self
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp nd
    let t := ts.insert (d.base p) (markRow base .nil .nil .nil)
    have blank : NoStrays d t ps := by
      intro k r hit miss
      by_cases eq : k = d.base p
      · subst k
        rw [show t = _ from rfl, Finmap.lookup_insert] at hit
        obtain rfl := Option.some.inj hit
        simp [ClearMark, markRow]
      · rw [show t = _ from rfl, Finmap.lookup_insert_of_ne _ eq] at hit
        exact clear k r hit (by simp [eq, miss])
    have rest : ScanPointers d t ps is := by
      intro q k hq
      have ne : d.base q ≠ d.base p := fun e => absent
        (List.mem_map.mpr ⟨q, (List.of_mem_zip hq).1, e⟩)
      rw [show t = _ from rfl, Finmap.lookup_insert_of_ne _ ne]
      exact points q k (.tail _ hq)
    obtain ⟨a, path, reset⟩ := ih unique blank rest
    exact ⟨_, .cons read ticket back rd hx hy ptr path, reset⟩

theorem old_no_strays (path : LivePath12 d m ts prev first last ps is clean)
    (blank : BlankMarks clean) : NoStrays d ts ps := by
  intro i r rd miss
  have eq := path_untouched (i := i) path (fun p hp e => miss (List.mem_map.mpr ⟨p, hp, e⟩))
  exact blank i r (eq.trans rd)

end DCH.Unified.Bootstrap.Functor
