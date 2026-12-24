module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Direction
import Mathlib.Tactic

/-! Corner tests use only the two historical input points and the two actual endpoints of the raw edge. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open ColumnRay Wing
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
  {a b c d : Loc} {k j : Cut}

open FingerTree24Mut
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {back : Bool} {cert : PointCertificate S T H} {j₀ : ColumnRay.Shot}
  {P Q : Point} {s t : State} {r r' : Fin 32}

structure Probe (x : Data) (sd : Bool) (f : Heap) (τ : Params)
    (cert : PointCertificate S T H) (j : ColumnRay.Shot) (back : Bool) : Prop where
  surface : Surface x sd f τ T H
  signs : ClippedSigns f x sd τ
  setup : Setup x sd τ f cert j back
  ends : Refine.Ends f j.line

structure Armed (f : Heap) (j : ColumnRay.Shot) (s : State) : Prop where
  regs : RayRegs s j
  sub : CertRefine.Seed.Contains f s.heap

theorem Armed.keep (arm : Armed f j₀ s) (keep : KeepHigh s t) : Armed f j₀ t :=
  ⟨arm.regs.keep keep,by rw [keep.1];exact arm.sub⟩

def Found (x : Data) (sd back : Bool) (τ : Params) (cert : PointCertificate S T H)
    (j : ColumnRay.Shot) (t : State) :=
  ∃ a b rt, HitRegs t a b rt ∧
    Scan.Contact τ (if back then cert.left else cert.right) a b j.line ∧
    (∀ y ∈ b, ColumnRay.Oriented x sd a y) ∧ RayHit x sd a b rt

def Result (x : Data) (sd back : Bool) (τ : Params) (cert : PointCertificate S T H)
    (j : ColumnRay.Shot) (cont : State → Prop) (t : State) :=
  RayRegs t j ∧ (Found x sd back τ cert j t ∨ cont t)

def Good (op : Machine) (s : State) (n : ℕ) (R : State → Prop) :=
  ∃ t, op.Runs s t n s.size ∧ t.heap = s.heap ∧ saved t = saved s ∧ R t

theorem Good.mono {op : Machine} {n m : ℕ} {R R' : State → Prop}
    (go : Good op s n R) (le : n ≤ m) (h : ∀ t, R t → R' t) : Good op s m R' := by
  obtain ⟨t,run,hp,sv,q⟩ := go
  exact ⟨t,run.mono le le_rfl,hp,sv,h t q⟩

theorem Probe.inspect {hit next : Machine} {m n : ℕ} {R : State → Prop}
    (probe : Probe x sd f τ cert j₀ back) (arm : Armed f j₀ s)
    (p : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a b)
    (mk : k ∈ x.cuts sd) (cr : Crossing T H τ a b k)
    (i : 16 ≤ r.val) (i' : 16 ≤ r'.val)
    (lo : s.reg (port r) = .ptr a.addr) (hi : s.reg (port r') = .ptr b.addr)
    (own : s.reg (port 25) = .ptr k.addr)
    (success : ∀ t, KeepHigh s t → Reach back cert τ j₀ (meet τ a b k) → Good hit t m R)
    (miss : ∀ t, KeepHigh s t → Below back cert τ j₀ (meet τ a b k) → Good next t n R) :
    Good (testCutNear r r' back hit next) s (nearFee back m n) R := by
  have lane := probe.surface.lane
  obtain ⟨read,l,r⟩ := cache_of_cut mk probe.surface.pins
  refine testCutNear_runs i i' arm.regs lo hi own (link_of_mem p.mem.1 lane.pin)
    (link_of_mem p.mem.2 lane.pin) read probe.ends (lane.pin.caches _ p.mem.1)
    (lane.pin.caches _ p.mem.2) l r p.mem.1 p.mem.2 mk probe.setup.edge.2.2.1 probe.signs
    cr.den arm.sub ?_ ?_
  · intro t keep forward le
    refine success t keep ⟨?_,le⟩
    rw [probe.setup.origin] at forward
    cases back <;> simpa [axis,meet] using forward
  intro t keep test
  refine miss t keep ?_
  intro past
  rcases test with bad|good
  · rw [probe.setup.origin] at bad
    exfalso
    cases back <;> simp [axis,meet] at bad past <;> exact bad.not_ge past
  exact good

theorem Probe.on_edge (probe : Probe x sd f τ cert j₀ back) (arm : Armed f j₀ s)
    (pair : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a b)
    (face : Across back T H (a.eval τ) (b.eval τ) P Q)
    (under : Below back cert τ j₀ P) (reach : Reach back cert τ j₀ Q)
    (safe : r'.val ≠ 28) (lo : s.reg (port r) = .ptr a.addr)
    (hi : s.reg (port r') = .ptr b.addr) (cont : State → Prop) :
    Good ((setEdgeStep r r').toRoutine (port 27)) s 9 (Result x sd back τ cert j₀ cont) := by
  obtain ⟨t,go,hp,sv,rr,hit⟩ := setEdge_runs safe arm.regs lo hi
    (link_of_mem pair.mem.1 probe.surface.lane.pin)
    (link_of_mem pair.mem.2 probe.surface.lane.pin) arm.sub
  exact ⟨t,go,hp,sv,rr,.inl ⟨a,some b,none,hit,face.contact probe.setup
    (pair.eval probe.surface.lane.chain.order).2.2.1 under reach,
    by simpa using oriented_of_cons pair,.edge pair⟩⟩

theorem Probe.on_cut (probe : Probe x sd f τ cert j₀ back) (arm : Armed f j₀ s)
    (mk : k ∈ x.cuts sd)
    (face : Across back T H (k.left.eval τ) (k.right.eval τ) P Q)
    (under : Below back cert τ j₀ P) (reach : Reach back cert τ j₀ Q)
    (own : s.reg (port 25) = .ptr k.addr) (cont : State → Prop) :
    Good (setCutStep.toRoutine (port 27)) s 9 (Result x sd back τ cert j₀ cont) := by
  obtain ⟨t,go,hp,sv,rr,hit⟩ := setCut_runs arm.regs own (cache_of_cut mk probe.surface.pins).1 arm.sub
  exact ⟨t,go,hp,sv,rr,.inl ⟨k.left,some k.right,some k.addr,hit,
    face.contact probe.setup (probe.surface.valid _ mk) under reach,
    fun _ h => by cases Option.some.inj h; exact .inr ⟨k,mk,rfl,rfl⟩,.cut mk⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
