module
public import DCH.Unified.Merger.DisjointCoreCreate.CellVisit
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

open Archive SymbolicCreate Bridge Anchors Back Bands
namespace Cell

variable {x : Data} {I J : Inputs} {t : Params} {d : Bool} {r : ℝ}
  {base : Bank} {h f : Heap} {peak : ℕ}

def inv (I J : Inputs) (x : Data) (t : Params) (d : Bool) (r : ℝ) (base : Bank)
    (peak : ℕ) (gs : List SymGap) (s : Bank) (c : ℕ) :=
  Running I J x t d r base.heap peak gs s c ∧ ∀ i, Bands.slot s i = Bands.slot base i

theorem visitor (src : Sources I x) (pr : Projection x I J t) (body : Assembled x h) (inc : HeapSub h base.heap)
    (ord : ((x.lane d).map (Payload.key r)).Pairwise (· < ·)) :
    Origins.Visitor (Origins.book I x d) base.heap (visit d) peak (inv I J x t d r base peak) := by
  refine ⟨fun a => (Nat.le_add_right ..).trans a.1.room,fun a => a.1.inc,?_⟩
  intro gs g s u c a same pos lo hi
  have run := a.1.same same
  obtain ⟨v,k,go,fr,room_,radius,n,le,cs,done_⟩ := step src pr body inc ord run lo hi
  have plan_ : Placed (x.lane d) (x.lane (!d)) t gs := by
    have full := a.1.plan
    exact ⟨fun _ m => full.width _ (List.mem_append_left _ m),
      (List.pairwise_append.mp full.order).1,fun _ m => full.ends _ (List.mem_append_left _ m)⟩
  refine ⟨v,_,_,go,⟨⟨room_,radius,plan_,⟨n,rfl,cs⟩,done_⟩,?_⟩,fr.cursor pos,le⟩
  intro i
  have lim : (pin i).val < 35 := by change i.val < 35;omega
  exact (fr _ lim).trans ((same.slot i).trans (a.2 i))

def size (x : Data) (d : Bool) := (x.lane d).length + (x.lane (!d)).length
def effort (x : Data) (I J : Inputs) (d : Bool) (t : Params) :=
  16*(cells I d).length+14+credit (size x d) (mass (J.side d).toFinset t (cells I d))

theorem loop_runs (src : Sources I x) (pr : Projection x I J t) (body : Assembled x h) (inc : HeapSub h base.heap)
    (ord : ((x.lane d).map (Payload.key r)).Pairwise (· < ·))
    (st : Origins.Staged x I d f base)
    (p : Placed (x.lane d) (x.lane (!d)) t (cells I d))
    (nil : base.reg (port 0) = .nil) (rad : base.reg (port 37) = .scalar r)
    (l : base.reg (port 35) = Payload.last (x.lane d))
    (y : base.reg (port 36) = Payload.last (x.lane (!d))) :
    ∃ u ss, (Origins.forCells (visit d)).Runs base u (effort x I J d t)
      (base.size+7*mass (J.side d).toFinset t (cells I d)) ∧
      ChainAt base.heap u.heap (u.reg (port 0)) ss ∧ History I x d r base.heap u.heap (cells I d) ss ∧
      ∀ i, Bands.slot u i = Bands.slot base i := by
  let k := mass (J.side d).toFinset t (cells I d)
  have init : Running I J x t d r base.heap (base.size+7*k) (cells I d) base (credit (size x d) k) := by
    refine ⟨le_rfl,rad,p,⟨_,rfl,?_⟩,[],[],by simp,by rw [nil];exact ChainAt.start _,.nil⟩
    intro g _
    rw [l,y]
    exact ⟨_,_,Back.start ..,Back.start ..,rfl⟩
  obtain ⟨u,_,go,out,keep⟩ := Origins.forCells_runs (visitor src pr body inc ord) st
    (fun _ e => ⟨init.same e,e.slot⟩)
  obtain ⟨gs,ss,eq,chain,trace⟩ := out.saved
  rw [List.nil_append] at eq
  exact ⟨_,_,go,chain,eq.symm ▸ trace,keep⟩

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
