module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinBridge
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Put
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Refresh
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Compressed
public import DCH.Unified.Merger.SpineFront.Sheltered
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Repair

abbrev Suite := Routine 4096 10
abbrev Notes := Fin 4096 → Word
def pinCost := 167111 + 1 + (10 + 1 + ((SpineCore.Init.Pin.rate + 11)*6+1 + 1))
def serviceCost := pinCost + 4096

def serviceSlot : Fin 4096 ↪ Fin R_core :=
  ⟨fun i => ⟨128 + i.val, by
    unfold R_core DisjointCore.spare
    have h := (MergerReplace.allowance (predicateBank + PointerBridgeSearch.PtrRegs +
      SymbolicApply.ApplyRegs + SymbolicCreate.CreateRegs + CertRefine.Color.R)).property
    unfold predicateBank at h ⊢
    omega⟩, fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩

def access : Fin 4096 ↪ Fin R_back := serviceSlot.trans (Fin.castAddEmb Total)

theorem beyond (i : Fin 4096) : 128 ≤ (serviceSlot i).val := Nat.le_add_right ..

theorem notZero (i : Fin 4096) : access i ≠ zero := by
  intro e
  have := congrArg Fin.val e
  change 128+i.val = 0 at this
  omega

theorem notRoot (i : Fin 4096) : access i ≠ rootPort := by
  intro e
  have := congrArg Fin.val e
  change 128+i.val = 9 at this
  omega

def Service (h : Heap) (code : Suite) (regs : Notes) (g : Heap) : Prop :=
  ∀ {u b}, Split u h b → ∃ t, code.Runs ⟨regs,u⟩ t serviceCost u.keys.card ∧ Split t.heap g b

structure Frame (h g : Heap) : Prop where
  keys : g.keys = h.keys
  same : ∀ i r, g.lookup i = some r → ∃ s, h.lookup i = some s ∧ ∀ j : Fin 10, j ≠ 8 → s j = r j

theorem Frame.low {h g : Heap} (a : Frame h g) : Hull.Low g h := by
  intro i r lk
  obtain ⟨s,rd,eq⟩ := a.same i r lk
  exact ⟨s,rd,fun k lt => eq k (by omega)⟩

theorem Frame.read {h g : Heap} (a : Frame h g) : IndexedHull.Reads g h := by
  intro i k v f test
  obtain ⟨r,lk,eq⟩ := f
  obtain ⟨s,rd,same⟩ := a.same i r lk
  exact ⟨s,rd,(same k (by rcases test with l|⟨l,_⟩ <;> omega)).trans eq⟩

/-- Owner repair may update fields six and seven. All fields used to
read the base hull must remain available on the delivery path. -/
structure DeliveryRows (h g : Heap) : Prop where
  keys : g.keys = h.keys
  low : Hull.Low g h

structure Prepared (x : Data) (tab : IncidentTable) (w : SpineBack.Window)
    (J : Inputs) (G : Finset Point) (root : ℕ) (placed h : Heap) where
  code : Suite
  accepts : Notes → Prop
  target : Heap
  actual : Heap
  masks : ℕ → Prop
  packing : Packed masks target actual
  locs : ∀ i, masks i → i ∈ x.all.map Loc.addr
  shelter : ∀ d, ∀ v ∈ x.lane d, masks v.addr → SpineFront.Sheltered (x.lane d) v
  cuts : ∀ d, ∀ v ∈ (w.cuts d).mid, ¬ masks v.addr
  clear : ∀ d, w.dirty d = []
  limits : ∀ d i, w.limit d = .ptr i → ¬ masks i
  reset : ∀ z ∈ w.sites.mid, z.hi.kind = .equality → ¬ masks z.hi.vertex.addr
  action : ∀ regs, accepts regs → Service h code regs actual
  frame : DeliveryRows h target
  prior : Restored x placed h
  incoming : Incoming x tab w J G root placed target

theorem unpacked (h : Heap) : Packed (fun _ => False) h h := by
  constructor
  intro i
  cases h.lookup i <;> simp [compress]

def idle {x : Data} {tab : IncidentTable} {w : SpineBack.Window}
    {J : Inputs} {G : Finset Point} {root : ℕ} {placed h : Heap}
    (clear : ∀ d, w.dirty d = []) (a : Incoming x tab w J G root placed h) : Prepared x tab w J G root placed h :=
  ⟨rCopy 0 0,fun _ => True,h,h,fun _ => False,unpacked h,
    fun _ e => e.elim,fun _ _ _ e => e.elim,fun _ _ _ e => e.elim,clear,
    fun _ _ _ e => e.elim,fun _ _ _ e => e.elim,fun regs _ {u b} split =>
    ⟨_,(rCopy_runs (⟨regs,u⟩ : Store 4096 10) 0 0).mono (by unfold serviceCost; omega) le_rfl,split⟩,
    ⟨rfl,fun i r rd => ⟨_,rd,fun _ _ => rfl⟩⟩,Restored.of_incoming a,a⟩

end Repair

end DCH.Unified.Merger.PhysMergerFinal.Finish
