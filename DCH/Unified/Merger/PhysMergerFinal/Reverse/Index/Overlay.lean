module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Children
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine
open DCH.Unified.JoinDelete Cleanup

open Refine MergerCharges
open FingerTree24Mut (Step)

open SymbolicApply

variable {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd : Bool} {τ : Params}
  {f g h : Heap} {i : ℕ} {r : TieBookWrapper.Row} {a b : Word} {v : Loc} {p : TaggedPoint}

/-- Cache fields four and five are temporarily reused. A cut-point row has a
null backlink and must remain exactly as it was. -/
structure Safe (f g : Heap) : Prop where
  keys : g.keys = f.keys
  read : ∀ {i r}, f.lookup i = some r → ∃ q, g.lookup i = some q ∧
    (∀ k, k ≠ 4 → k ≠ 5 → q k = r k) ∧ (r 6 = .nil → q = r)

theorem Safe.refl (f : Heap) : Safe f f :=
  ⟨rfl,fun rd => ⟨_,rd,fun _ _ _ => rfl,fun _ => rfl⟩⟩

theorem Safe.mem (safe : Safe f g) (i : ℕ) : i ∈ g ↔ i ∈ f := by
  rw [←Finmap.mem_keys,safe.keys,Finmap.mem_keys]

theorem Safe.symm (safe : Safe f g) : Safe g f := by
  refine ⟨safe.keys.symm,?_⟩
  intro i row rd
  obtain ⟨q,rq⟩ := Finmap.mem_iff.mp ((safe.mem i).mp (Finmap.mem_of_lookup_eq_some rd))
  obtain ⟨_,rr,h,nil⟩ := safe.read rq
  obtain rfl := Option.some.inj (rr.symm.trans rd)
  exact ⟨_,rq,fun _ a b => (h _ a b).symm,fun e => (nil ((h 6 (by decide) (by decide)).symm.trans e)).symm⟩

theorem Safe.trans (one : Safe f g) (two : Safe g h) : Safe f h := by
  refine ⟨two.keys.trans one.keys,?_⟩
  intro i row rd
  obtain ⟨_,r,a,n⟩ := one.read rd
  obtain ⟨_,q,b,m⟩ := two.read r
  refine ⟨_,q,fun k h j => (b k h j).trans (a k h j),fun e => ?_⟩
  rw [m (by rw [n e];exact e),n e]

def mark (r : TieBookWrapper.Row) (a b : Word) := Function.update (Function.update r 4 a) 5 b

theorem mark_safe (rd : f.lookup i = some r) (live : r 6 ≠ .nil) (a b : Word) :
    Safe f (f.insert i (mark r a b)) := by
  refine ⟨?_,?_⟩
  · rw [keys_insert_eq];exact Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  intro j row lk
  by_cases eq : j = i
  · subst j
    obtain rfl := Option.some.inj (lk.symm.trans rd)
    exact ⟨_,Finmap.lookup_insert _,by intro k a b; simp [mark,a,b],fun e => (live e).elim⟩
  exact ⟨_,by rw [Finmap.lookup_insert_of_ne _ eq];exact lk,fun _ _ _ => rfl,fun _ => rfl⟩

theorem Safe.tag (safe : Safe f g) (old : TaggedPointRow f i p) :
    TaggedPointRow g i p := by
  obtain ⟨_,rd,x,y,z⟩ := old
  obtain ⟨_,lk,eq,_⟩ := safe.read rd
  exact ⟨_,lk,(eq _ (by decide) (by decide)).trans x,
    (eq _ (by decide) (by decide)).trans y,(eq _ (by decide) (by decide)).trans z⟩

theorem Safe.cache (safe : Safe f g) (old : Access.Cache f v) : Access.Cache g v := by
  obtain ⟨_,rd,x,y,z,w⟩ := old
  obtain ⟨_,lk,eq,_⟩ := safe.read rd
  exact ⟨_,lk,(eq _ (by decide) (by decide)).trans x,
    (eq _ (by decide) (by decide)).trans y,(eq _ (by decide) (by decide)).trans z,
    (eq _ (by decide) (by decide)).trans w⟩

theorem Safe.pins (safe : Safe f g) (old : SpineFront.SurvivingCutPins x f) :
    SpineFront.SurvivingCutPins x g := by
  intro d c mc
  obtain ⟨⟨dl,dr⟩,a,b,br,⟨_,_,ra,rb,la,lb⟩,_,row,u,v,w,z⟩ := old d c mc
  obtain ⟨_,rl,_,fl⟩ := safe.read dl
  obtain ⟨_,rr,_,fr⟩ := safe.read dr
  obtain ⟨_,xa,ea,_⟩ := safe.read ra
  obtain ⟨_,xb,eb,_⟩ := safe.read rb
  obtain ⟨_,xc,ec,_⟩ := safe.read row
  rw [fl rfl] at rl
  rw [fr rfl] at rr
  exact ⟨⟨rl,rr⟩,a,b,br,⟨_,_,xa,xb,(ea _ (by decide) (by decide)).trans la,
    (eb _ (by decide) (by decide)).trans lb⟩,_,xc,(ec _ (by decide) (by decide)).trans u,
    (ec _ (by decide) (by decide)).trans v,(ec _ (by decide) (by decide)).trans w,
    (ec _ (by decide) (by decide)).trans z⟩

theorem Safe.pin (safe : Safe f g) (old : PinnedLane x f sd) : PinnedLane x g sd := by
  refine ⟨?_,fun _ m => safe.tag (old.caches _ m),safe.pins old.pins,old.owner⟩
  intro pre v post eq
  obtain ⟨_,rd,a,b,c,d⟩ := old.links _ _ _ eq
  obtain ⟨_,lk,h,_⟩ := safe.read rd
  exact ⟨_,lk,(h _ (by decide) (by decide)).trans a,
    (h _ (by decide) (by decide)).trans b,(h _ (by decide) (by decide)).trans c,
    by rw [h 7 (by decide) (by decide)]; exact d⟩

theorem Safe.visible {d : BoundRec} (safe : Safe f g) (old : Access.Visible f d) :
    Access.Visible g d := by
  intro l ml
  obtain ⟨a,b,c,d⟩ := old l ml
  exact ⟨safe.tag a,safe.tag b,fun _ m => safe.tag (c _ m),fun _ m => safe.tag (d _ m)⟩

theorem Safe.lane (safe : Safe f g) (old : LaneAccess x sd f τ S) : LaneAccess x sd g τ S :=
  ⟨old.chain,safe.pin old.pin,fun _ m => safe.cache (old.cache _ m),fun i =>
    ⟨fun b vis => (old.accurate i).1 b (safe.symm.visible vis),
     fun b vis => (old.accurate i).2 b (safe.symm.visible vis)⟩⟩

theorem Safe.path {loc : Point → Loc} (safe : Safe f g) (old : Wing.Path true T H τ f loc) :
    Wing.Path true T H τ g loc := by
  refine ⟨old.eval,fun _ m => safe.tag (old.cache _ m),?_⟩
  intro a b arc
  obtain ⟨_,_,j,_,ca,back,ra,ptr,rj,more⟩ := old.edge a b arc
  obtain ⟨_,xc,ec,_⟩ := safe.read ca
  obtain ⟨_,xa,ea,_⟩ := safe.read ra
  obtain ⟨_,xj,ej,_⟩ := safe.read rj
  refine ⟨_,_,j,_,xc,(ec _ (by decide) (by decide)).trans back,
    xa,(ea _ (by decide) (by decide)).trans ptr,xj,?_⟩
  rcases more with ⟨nil,eq⟩|⟨i,_,p,r,h⟩
  · exact .inl ⟨(ej _ (by decide) (by decide)).trans nil,(ej _ (by decide) (by decide)).trans eq⟩
  obtain ⟨_,q,e,_⟩ := safe.read r
  exact .inr ⟨i,_,(ej _ (by decide) (by decide)).trans p,q,(e _ (by decide) (by decide)).trans h⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
