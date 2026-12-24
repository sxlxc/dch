module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedRoute
public import DCH.Unified.Merger.SpineBack.Window
import Mathlib.Tactic

/-! The spine overlay can change only nil pointers in high fields. A non-nil locator index or node tag is preserved before and after the hull writes. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace IndexedHull

open Hull (Edge Field PointAt Frame)
variable {x : Data} {j : Bypasses} {s : Mem} {h f g : Heap} {a b c : ℕ}
  {es : List Edge} {zs : List Job}

open PerturbCmp
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {I J : Inputs} {H : Finset Point} {u : Point → ℕ} {t : Params} {l r : Loc}
  {z : Hull.Window} {v : TieBookWrapper.Data} {ps : List Point} {o : OwnerRec}
  {root : ℕ} {y : Data}
  {tab : IncidentTable} {i : IncidentRec}

open SpineBack SpineCore
variable {core : Heap} {w : SpineBack.Window}

theorem before_poke {k : Fin 10} {m : ℕ} {value : Word} {q : ℕ} {j : Fin 10} {b : Word}
    (field : Field (updField h (some m) k value) q j b) (ne : j ≠ k) :
    Field h q j b := by
  obtain ⟨_,rd,eq⟩ := field
  have live := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  rw [updField_keys] at live
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
  refine ⟨_,lk,?_⟩
  by_cases e : m = q
  · subst m
    rw [updField_lookup_self _ _ lk] at rd
    obtain rfl := Option.some.inj rd
    exact (Function.update_of_ne ne ..).symm.trans eq
  rw [updField_lookup_ne _ _ (mt Option.some.inj e),lk] at rd
  cases rd
  exact eq

theorem before_wipe (h : Heap) (ls : List Loc) : Reads (Wipe.wipe h ls) h := by
  induction ls generalizing h with
  | nil => exact fun lk _ => lk
  | cons l ls ih =>
    intro n k w lk free
    exact before_poke (ih _ lk free) (by omega)

theorem before_sew (h : Heap) (es : List Hull.Edge) : Reads (Hull.sew h es) h := by
  induction es generalizing h with
  | nil => exact fun lk _ => lk
  | cons e es ih =>
    intro n k w lk free
    have read := ih (Hull.stitch h e) lk free
    exact before_poke (before_poke read (by omega)) (by omega)

theorem at_commit (incoming : Incoming y tab w J H root g (z.heap v ps core)) :
    Reads g core := by
  intro n k word lk test
  obtain ⟨r,rd,val⟩ := lk
  obtain ⟨row,read,eq⟩ := incoming.normalized.rows _ _ rd
  have same : row k = r k := by
    rcases eq k with e|⟨ge,nil,_⟩
    · exact e
    rcases test with low|⟨_,ne⟩
    · omega
    exact (ne (val.symm.trans nil)).elim
  have step : Field (w.clean (z.heap v ps core)) n k word := ⟨_,read,same.trans val⟩
  have hold := before_wipe (z.heap v ps core) w.touched step test
  exact before_sew _ (z.edges v ps) (before_poke hold (by omega)) test

theorem commit_path (graph : Graph y root h) (placement : Placement h g y.all.toFinset tab)
    (logic : Logical y J H u) (slots : ∀ v ∈ y.all, OwnerSlots y v (tab v))
    (iv : Interval z v ps y) (same : ∀ b, nodes y b = nodes x b)
    (incoming : Incoming y tab w J H root g (z.heap v ps core)) (tracks : Tracks x j core) :
    Path x core z.pre z.post (z.edges v ps) :=
  Commit.route ⟨graph,placement,slots,same,Reads.atLoc (at_commit incoming),tracks⟩ logic iv

end IndexedHull

end DCH.Unified.Merger.PhysMergerFinal.Finish
