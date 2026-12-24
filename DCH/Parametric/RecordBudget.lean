module

public import DCH.Parametric.RecordErase
public import DCH.Parametric.TraceWork
import Mathlib.Tactic

/-! Price the real weaving of tagged carry streams at every promotion.
The logarithm of the fan-in is absorbed by the number of ranks, and
the block-header potential also pays for historically empty inputs. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.RecordCatalog
open Kinetic ChainTree Tournament IntervalTree Sentinels.Symbolic.RecordKeys Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {A : Instance H D} {j : ℕ}

theorem publish_degree {σ rep d} (h base g : ℕ) (s : Cache Tree d) (seed : Tree) (bs : Buckets (Route d))
    (xs : List (Birth (σ:=σ) rep)) (ok : ∀ q∈bs,q.length<g) :
    ∀ z∈(publish h s base seed bs xs).changes,z.old.length≤g := by
  induction bs generalizing xs base seed with
  | nil => intro _ m;cases xs <;> contradiction
  | cons q qs ih =>
    cases xs with
    | nil => intro _ m;contradiction
    | cons b more =>
      intro z mem;rcases List.mem_cons.mp mem with eq|rest
      · subst z;change (collect (seed::q.map s.get)).ret.length≤g
        rw [(collect_ok _).1,List.length_map,List.length_cons,List.length_map]
        exact ok _ List.mem_cons_self
      · exact ih _ _ _ (fun a m => ok _ (List.mem_cons_of_mem _ m)) z rest

def unit (j : ℕ) := 500*(degreeLog j+1)
theorem fee_bound (j : ℕ) (zs : List Promotion) (ok : ∀ z∈zs,z.old.length≤degree j) :
    (zs.map fee).sum ≤ unit j*(flow zs+fanins zs+zs.length) := by
  induction zs with
  | nil => simp [flow,fanins]
  | cons z zs ih =>
    have l : Nat.clog 2 z.old.length≤degreeLog j := Nat.clog_le_of_le_pow (ok _ List.mem_cons_self)
    have step := Nat.mul_le_mul_right ((z.old.map lineCount).sum+lineCount z.issued.born+z.old.length+1)
      (Nat.mul_le_mul_left 100 (Nat.succ_le_succ l))
    have tail := ih (fun x m => ok _ (List.mem_cons_of_mem _ m))
    change fee z+(zs.map fee).sum≤unit j*((z.old.map lineCount).sum+lineCount z.issued.born+flow zs+(z.old.length+fanins zs)+(zs.length+1))
    have extra := Nat.mul_le_mul_right ((z.old.map lineCount).sum+lineCount z.issued.born+z.old.length+1)
      (Nat.mul_le_mul_right (degreeLog j+1) (by decide : 100≤500))
    change fee z≤100*(degreeLog j+1)*_ at step
    have step' := step.trans extra
    change fee z≤unit j*((z.old.map lineCount).sum+lineCount z.issued.born+z.old.length+1) at step'
    linarith only [step',tail]

def reserve (f : Frame hs A j) :=
  unit j*(f.load+4*f.chunkBank+3*(f.store.views f.valid).length)

theorem add_price (f : Frame hs A j) (p : Point) (large room fresh) (tag : Point→ℕ) (t : Table)
    (ok : HeapRows tag t (allPieces (f.store.views f.valid)) f.fresh) :
    let z := f.add p large room fresh
    let got := addRows t z.data (Row.ofPoint tag p)
    got.time+reserve z.after≤reserve f+100000*j := by
  let z := f.add p large room fresh
  let got := addRows t z.data (Row.ofPoint tag p)
  have paid := (addRows_ok f p large room fresh tag t ok).2.2
  obtain ⟨_,_,_,joins,_⟩ := add_origin hs f.store (degree j) (rankBudget j) p z.data z.returned
  have norm := (Blocks.schedule_spec (n:=f.epoch.count) (g:=degree j) (Nat.pow_le_pow_right (by decide) (epoch_scales large).1 : (2:ℕ)^1≤2^degreeLog j)).1
  have well (q) (m : q∈f.epoch.head.ranks) : q.length<degree j :=
    norm _ (f.epoch.valid.2.1.1 ▸ List.mem_map_of_mem m)
  have good (v) (m : v∈z.data.joins) : v.old.length≤degree j :=
    publish_degree _ _ _ _ _ _ _ well v (joins ▸ m)
  have max := fee_bound j z.data.joins good
  have ⟨slots,nontriv⟩ := add_slots f p large room fresh
  have vol := add_volume f p large room fresh
  have credits := z.issued
  let n := (f.store.views f.valid).length
  let a := (z.after.store.views z.after.valid).length
  let b := z.data.joins.length
  let fo := flow z.data.joins
  let fn := fanins z.data.joins
  let v := z.data.volume
  let h := rankBudget j
  change fn+a=n+1+b at slots
  change 2*b≤fn at nontriv
  have volume : fo≤v := Nat.le_add_left ..
  have balance : fo+fn+b+(z.after.load+4*z.after.chunkBank+3*a)≤f.load+4*f.chunkBank+3*n+28*h+3 := by
    change v+z.after.load≤f.load+4*h*z.data.issues at vol
    change z.data.issues*h+z.after.chunkBank≤f.chunkBank+7*h at credits
    nlinarith only [volume,vol,credits,slots,nontriv]
  have scaled := Nat.mul_le_mul_left (unit j) balance
  have numeric := (epoch_scales large).2.2.2.1
  change (degreeLog j+1)*(h+1)≤6*j at numeric
  have addfee : unit j*(28*h+3)+40≤100000*j := by
    unfold unit;nlinarith only [numeric,large,Nat.zero_le (degreeLog j),Nat.zero_le h]
  change got.time≤(z.data.joins.map fee).sum+40 at paid
  change (z.data.joins.map fee).sum≤unit j*(fo+fn+b) at max
  change got.time+unit j*(z.after.load+4*z.after.chunkBank+3*a)≤unit j*(f.load+4*f.chunkBank+3*n)+100000*j
  linarith only [scaled,paid,max,addfee]

theorem erase_price (f : Frame hs A j) (i : Address) (c : Cell (epochHeight j)) (read live large mon)
    (tag : Point→ℕ) (t : Table) (ok : HeapRows tag t (allPieces (f.store.views f.valid)) f.fresh) :
    let z := f.erase i c read live large mon
    let got := eraseRows t (f.chunks.get c.slot) f.fresh (rankBudget j) (Row.ofPoint tag c.line)
      (z.data.primary.exposed.map (Row.ofPoint tag)) z.data.primary.hit
    got.time+3*z.data.primary.exposed.length+reserve z.after≤reserve f+100000*j := by
  let z := f.erase i c read live large mon
  let got := eraseRows t (f.chunks.get c.slot) f.fresh (rankBudget j) (Row.ofPoint tag c.line)
    (z.data.primary.exposed.map (Row.ofPoint tag)) z.data.primary.hit
  have paid := (eraseRows_ok f i c read live large mon tag t ok).2.2
  let v := z.data.volume
  let h := rankBudget j
  change got.time+3*z.data.primary.exposed.length≤400*v+600*(j+1) at paid
  have vol := erase_volume f i c read live large mon
  have issued := z.issued
  change v+z.after.load≤f.load+4*h*z.data.issues at vol
  change z.data.issues*h+z.after.chunkBank≤f.chunkBank+7*h at issued
  let n := (f.store.views f.valid).length
  let a := (z.after.store.views z.after.valid).length
  have slots : a=n := by
    change (z.after.epoch.head.ranks.flatten.map _).length=(f.epoch.head.ranks.flatten.map _).length
    simp only [List.length_map,z.ranks]
  have small : 400≤unit j := by unfold unit;omega
  have room := Nat.mul_le_mul_right v small
  have conservation : v+(z.after.load+4*z.after.chunkBank+3*a)≤f.load+4*f.chunkBank+3*n+28*h := by nlinarith only [vol,issued,slots]
  have scaled := Nat.mul_le_mul_left (unit j) conservation
  have sizes := (epoch_scales large).2.2.2.1
  change (degreeLog j+1)*(h+1)≤6*j at sizes
  have extra : unit j*(28*h)+600*(j+1)≤100000*j := by
    unfold unit;nlinarith only [sizes,large,Nat.zero_le (degreeLog j),Nat.zero_le h]
  change got.time+3*z.data.primary.exposed.length+unit j*(z.after.load+4*z.after.chunkBank+3*a)≤unit j*(f.load+4*f.chunkBank+3*n)+100000*j
  linarith only [scaled,extra,paid,room]


end DCH.Parametric.Outer.Catalog.RecordCatalog
