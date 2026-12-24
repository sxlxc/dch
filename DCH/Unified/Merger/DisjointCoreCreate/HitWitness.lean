module
public import DCH.Unified.Merger.DisjointCoreCreate.HitCapacity
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bridge SymbolicCreate Archive Anchors
namespace Capacity

def Routed (x : Data) (b : Bool) (l : Line) :=
  ∃ v, l.hitA = some v ∧ v ∈ x.lane (!b) ∧
    ∀ w ∈ l.hitB, Consecutive (x.lane (!b)) v w

def Witness (x : Data) (J : Inputs) (t : Params) (b : Bool)
    (Q : Finset (PointCertificate (J.side b).toFinset (J.side (!b)).toFinset (x.family t (!b))))
    (hi : Bool) (e : BoundRec) :=
  e.vertex ∈ x.lane b ∧ (∃ c ∈ Q, e.matches t hi (.selected c)) ∧ ∀ l ∈ e.line, Routed x b l

def Evidence (x : Data) (J : Inputs) (t : Params) (b : Bool) :=
  ∃ Q, PointCertificate.Maximal Q ∧ ∀ z ∈ x.archive b, ∀ hi,
    (z.endAt hi).kind = .established → Witness x J t b Q hi (z.endAt hi)

variable {x : Data} {I J : Inputs} {b hi : Bool} {t : Params}
open Incident Log

theorem witness {p : Loc} {q : EndSpec} {w : BoundRec} {g : Heap} {z : SymX}
    {L : Lists} (pr : Projection x I J t) (sp : Back.Spec I x b hi z q p) (row : Bound q w g)
    (kind : w.kind = .established)
    {Q : Finset (PointCertificate (J.side b).toFinset (J.side (!b)).toFinset
      ((ready (attach x L)).family t (!b)))}
    (maxi : PointCertificate.Maximal Q)
    (rel : ∀ m ∈ MergerInit.greedy none (MergerInit.Ray.stream I b),
      ∃ c ∈ Q, MergerInit.Agrees I.points t m (.ofCertificate c)) :
    Witness (ready (attach x L)) J t b Q hi (bound (label (attach x L)) w) := by
  let idx := label (attach x L)
  obtain ⟨i,j,rfl,_⟩ := row.rows
  obtain ⟨⟨m,mem,orig⟩,a,one,ma,pair⟩ := sp.initial kind
  obtain ⟨c,hc,agree⟩ := rel _ mem
  have ex : c.origin.1 = z.evalX t := by rw [← orig];exact agree.atOrigin.symm
  have correct := sp.correct pr ⟨Q,maxi,rel⟩ (.selected c) ex i j
  refine ⟨?_,⟨_,hc,contact idx correct⟩,?_⟩
  · obtain ⟨v,e,tie,_⟩ := sp.split
    have mv : q.vertex ∈ x.lane b := by
      rw [tie];cases hi
      · exact e.mem.2
      exact e.mem.1
    exact List.mem_map_of_mem (f:=Relabel.loc idx) mv
  intro l lk
  change some (line idx ⟨i,q.a,q.b,q.hitA,q.hitB,none⟩) = some l at lk
  obtain rfl := Option.some.inj lk
  refine ⟨Relabel.loc idx a,by simp [line,one],List.mem_map_of_mem ma,?_⟩
  intro v hv
  obtain ⟨u,mu,rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨ys,ws,eq⟩ := pair u mu
  exact ⟨ys.map (Relabel.loc idx),ws.map (Relabel.loc idx),by
    change (x.lane (!b)).map (Relabel.loc idx) = _
    rw [eq,List.map_append,List.map_cons,List.map_cons]⟩

end Capacity

end DCH.Unified.Merger.DisjointCoreCreate
