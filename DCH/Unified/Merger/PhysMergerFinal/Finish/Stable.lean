module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Origins
public import DCH.Unified.Merger.TwoPhaseEngine.StampWitness
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TipHistory
import Mathlib.Tactic

/-! Keep the history of the shortcuts across calls. Splitter information
may also be retained on the same graph witness. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open TwoPhaseEngine.Stamp (FreshArchive GuardedArchive)
open StaticCore
open TieBookWrapper (Returned)

/-- A bookkeeping choice for a repair. Creation can deposit a linear
supplement. The edit rate includes the amortized cost of the final join. -/
structure Pricing where
  balance : Inputs → Finset Point → Data → ℕ
  deposit : ℕ
  rate : ℕ
  initial : ∀ I, I.Legal → ∀ x, balance I ∅ x ≤ charge I x + deposit * volume I

def ordinary : Pricing := ⟨fun I _ x => charge I x,0,0,fun _ _ _ => Nat.le_add_right ..⟩

/-- A splitter that is already joined has a nonempty tree at either end.
This lets a moving face recover a single tree at an extreme guard. -/
def FirmTrees (x : Data) :=
  ∀ z ∈ x.both, ∀ i r, z.handle = .ptr i → z.storage.lookup i = some r →
    r 9 = .scalar 2 → r 0 ≠ .nil ∧ r 4 ≠ .nil

structure Invariant where
  holds : Data → Inputs → Finset Point → Prop
  start : ∀ {x I u}, Logical x I ∅ u → (∀ d, Chords x d) → FreshArchive x → x.Unanchored →
    (∀ d i dir, x.jump d i dir = none) → DisjointCoreCreate.Boundaries x → FirmTrees x → holds x I ∅
  pricing : Pricing

def bare : Invariant := ⟨fun _ _ _ => True, fun _ _ _ _ _ _ _ => trivial,ordinary⟩
def full : Invariant := ⟨fun x _ _ => FreshArchive x, fun _ _ fresh _ _ _ _ => fresh,ordinary⟩
def colored : Invariant := ⟨GuardedArchive, fun _ _ fresh _ _ _ _ => fresh.guards,ordinary⟩

structure StrongReady (P : Invariant) (d : Directory) (r : ℕ) (I : Inputs)
    (K : Finset Point) (u : Name) (k : ℕ) (h : Heap) : Prop where
  rep : SpineCoreRep d r I K u k h
  layout : ∃ x, HistoricalLayout x r I K u h ∧ TipHistory x I K ∧ P.holds x I K

variable {P : Invariant} {x y : Data} {r k : ℕ} {d : Directory} {I J : Inputs}
  {K G : Finset Point} {u : Name} {h : Heap}

theorem StrongReady.ready (a : StrongReady P d r I K u k h) :
    PhysMergerFinal.Ready d r I K u k h := by
  obtain ⟨_,lay,hist,_⟩ := a.layout
  exact hist.ready lay a.rep

theorem StrongReady.history (a : StrongReady P d r I K u k h)
    (lay : HistoricalLayout x r I K u h) : TipHistory x I K := by
  obtain ⟨_,old,hist,_⟩ := a.layout
  exact hist.transfer old lay

/-- Transport the full initial coloring to whichever witness the next call uses. -/
theorem StrongReady.guards (a : StrongReady full d r I K u k h)
    (lay : HistoricalLayout x r I K u h) : GuardedArchive x I K := by
  obtain ⟨_,old,_,fresh⟩ := a.layout
  exact TwoPhaseEngine.Stamp.FreshArchive.transport fresh
    ⟨old.physical,old.header⟩ ⟨lay.physical,lay.header⟩

theorem createStrong_runs (P : Invariant) {R C : ℕ} (width : R_core ≤ R)
    (allowance : max C_spine_create C_spine ≤ C)
    (d : Directory) (I : Inputs) (s : Store R 10) (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t r u k h w, (liftCreate width).Runs s t w (C * volume I + f.keys.card) ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr r ∧ StrongReady P d r I ∅ u k h ∧
      Returned (values d I ∅ u) t.heap h f (t.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
      w+k ≤ C * volume I := by
  let e := Fin.castLEEmb width
  let v := RegisterMap.gather e s
  obtain ⟨t,r,u,k,h,w,run,root,rep,out,paid,x,layout,chords,fresh,vacant,nil,clean,firm,_⟩ :=
    SpineFront.createSpineCore_at d I v f a b legal heap ds left right na nb
  have cap := Nat.mul_le_mul_right (volume I) ((le_max_left _ _).trans allowance)
  let z := RegisterMap.store e s.reg t
  have reg (i : Fin R_core) : z.reg (e i) = t.reg i := RegisterMap.inside ..
  have ready : StrongReady P d r I ∅ u k h :=
    ⟨rep.spine,x,⟨layout.physical,layout.logical,layout.header⟩,
      TipHistory.of_chords layout.logical chords,P.start layout.logical chords fresh vacant nil clean firm⟩
  refine ⟨z,r,u,k,h,w,(lift_runs width run).mono le_rfl (Nat.add_le_add_right cap _),?_,ready,?_,paid.trans cap⟩
  · exact (reg ⟨9,by have := hregs;omega⟩).trans root
  change Returned _ t.heap h f (z.reg (e ⟨0,by have := hregs;omega⟩)) _
  rw [reg]; exact out

/-- Fund the actual graph chosen during the previous publication. All
subsequent accesses can use this same splitter and archive witness. -/
structure FundedAt (P : Invariant) (d : Directory) (r : ℕ) (I : Inputs)
    (K : Finset Point) (u : Name) (k : ℕ) (h : Heap) (x : Data) : Prop where
  graph : AtGraph d r I K u (charge I x) h x
  history : TipHistory x I K
  extra : P.holds x I K
  amount : k = P.pricing.balance I K x

structure Funded (P : Invariant) (d : Directory) (r : ℕ) (I : Inputs)
    (K : Finset Point) (u : Name) (k : ℕ) (h : Heap) : Prop where
  layout : ∃ x, FundedAt P d r I K u k h x

theorem FundedAt.layout (a : FundedAt P d r I K u k h x) : HistoricalLayout x r I K u h := by
  obtain ⟨base,tab,g,live,logic,_,_,ov,hdr⟩ := a.graph
  exact ⟨⟨base,g,tab,live,ov⟩,logic,hdr⟩

theorem FundedAt.rep (a : FundedAt P d r I K u k h x) :
    SpineCoreRep d r I K u (charge I x) h := a.graph.rep

theorem FundedAt.strong (a : FundedAt P d r I K u k h x) :
    StrongReady P d r I K u (charge I x) h :=
  ⟨a.rep,x,a.layout,a.history,a.extra⟩

theorem FundedAt.change (a : FundedAt P d r I K u k h x)
    {e : Directory} (same : ∀ p ∈ I.points, e.base p = d.base p) :
    FundedAt P e r I K u k h x := by
  obtain ⟨base,tab,g,live,l,dir,cost,overlay,lk⟩ := a.graph
  refine ⟨⟨base,tab,g,live,l,⟨?_,?_,?_⟩,cost,overlay,lk⟩,a.history,a.extra,a.amount⟩
  · intro p m
    rw [same p m];exact dir.outside p m
  · intro p mp q mq eq
    exact dir.inj mp mq ((same p mp).symm.trans (eq.trans (same q mq)))
  intro v m j n
  obtain ⟨p,eq⟩ := dir.realBase v m j n
  exact ⟨p,eq.trans (same _ p).symm⟩

theorem Funded.rep (a : Funded P d r I K u k h) :
    SpineCoreRep d r I K u (charge I a.layout.choose) h :=
  a.layout.choose_spec.rep

theorem Funded.change (a : Funded P d r I K u k h)
    {e : Directory} (same : ∀ p ∈ I.points, e.base p = d.base p) :
    Funded P e r I K u k h :=
  ⟨_,a.layout.choose_spec.change same⟩

theorem createFunded_runs (P : Invariant) {R C : ℕ} (width : R_core ≤ R)
    (allowance : max (C_spine_create+P.pricing.deposit) C_spine ≤ C)
    (d : Directory) (I : Inputs) (s : Store R 10) (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t r u k h w, (liftCreate width).Runs s t w (C * volume I + f.keys.card) ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr r ∧ Funded P d r I ∅ u k h ∧
      Returned (values d I ∅ u) t.heap h f (t.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
      w+k ≤ C * volume I := by
  let e := Fin.castLEEmb width
  let v := RegisterMap.gather e s
  obtain ⟨t,r,u,k,h,w,run,root,_,out,paid,x,layout,chords,fresh,vacant,nil,clean,firm,graph⟩ :=
    SpineFront.createSpineCore_at d I v f a b legal heap ds left right na nb
  have cap := Nat.mul_le_mul_right (volume I) ((le_max_left _ _).trans allowance)
  rw [Nat.add_mul] at cap
  let z := RegisterMap.store e s.reg t
  have reg (i : Fin R_core) : z.reg (e i) = t.reg i := RegisterMap.inside ..
  have feq : k = charge I x := by obtain ⟨_,_,_,_,_,_,eq,_⟩ := graph;exact eq
  have ready : Funded P d r I ∅ u (P.pricing.balance I ∅ x) h :=
    ⟨x,feq ▸ graph,TipHistory.of_chords layout.logical chords,P.start layout.logical chords fresh vacant nil clean firm,rfl⟩
  refine ⟨z,r,u,_,h,w,(lift_runs width run).mono le_rfl
    (Nat.add_le_add_right ((Nat.le_add_right ..).trans cap) _),?_,ready,?_,?_⟩
  · exact (reg ⟨9,by have := hregs;omega⟩).trans root
  · change Returned _ t.heap h f (z.reg (e ⟨0,by have := hregs;omega⟩)) _
    rw [reg]; exact out
  have budget := P.pricing.initial I legal x
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish
