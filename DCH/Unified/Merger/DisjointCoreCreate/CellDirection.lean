module
public import DCH.Unified.Merger.DisjointCoreCreate.CellRate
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

open Archive Anchors SymbolicCreate Bands
open TieBookWrapper (volume)
open Filter
namespace Cell

def direction (d : Bool) : Bands.Code := .seq (pin 8) (Origins.stage d)
  (.seq (pin 8) (enter d) (.seq (pin 8) (Origins.forCells (visit d)) (cleanup d)))

variable {I : Inputs} {x : Data} {s : Bank} {h : Heap}

theorem direction_runs (legal : I.Legal) (src : ∀ d, (x.lane d).map Loc.point = source I ∅ d)
    (body : Assembled x h) (inc : HeapSub h s.heap) (input : InputsAt I s)
    (nodes : ∀ b, slot s (Bands.src b) = front ((x.lane b).map Loc.node))
    (cur : ∀ b, slot s (lanePort b) = first (x.lane b))
    (proj : ∀ᶠ t in levels, Bridge.Projection x I (painted t I ∅) t) (d : Bool) :
    ∃ u ss, (direction d).Runs s u (rate*volume I) (s.size+456*volume I) ∧
      Attached I x d s.heap u ss ∧ ∀ i : Port, i.val < 9 → i ≠ sitePort d → slot u i = slot s i := by
  obtain ⟨t,pr,ok⟩ := (proj.and (placed legal (sources src) proj d)).exists
  obtain ⟨base,tree,path⟩ := Origins.source_nodes ((body.lanes (!d)).extend inc)
    (Back.nodup (Back.sorted pr _))
  rw [← nodes,(sources src)] at path
  have cross : MergerInit.Retain.Crossings (MergerInit.windows (MergerInit.events I d)) := by
    intro g m p
    obtain ⟨⟨_,_,_,_,_,_,l,_⟩,⟨_,_,_,_,_,_,r,_⟩⟩ := windows_cross (sources src) _ m
    simp [l,r]
  obtain ⟨y,one,lists,low⟩ := Origins.linear (x:=x) legal input d cross tree path
  have sub : HeapSub h y.heap := fun _ _ l => lists.piles.inc _ _ (inc _ _ l)
  have hold (b) : slot y (lanePort b) = first (x.lane b) :=
    (low _ (by cases b <;> decide)).trans (cur b)
  obtain ⟨v,r,two,hp,nil,l,q,rad,br,save⟩ :=
    enter_runs (fun b => (body.lanes b).extend sub) hold d
  have copied := staged lists hp save
  have sub' : HeapSub h v.heap := by rw [hp];exact sub
  obtain ⟨w,ss,three,chain,tr,keep⟩ :=
    loop_runs (sources src) pr body sub' (Payload.increasing legal (src d) br) copied ok nil rad l q
  obtain ⟨u,k,four,out,cost,res⟩ := cleanup_runs copied keep chain tr
  have eq : v.size = y.size := by rw [Store.size,hp];rfl
  have sz := three.output_size
  rw [eq] at sz
  obtain ⟨work_,space_⟩ := linear pr (sources src) ok one.output_size sz cost
  refine ⟨u,ss,(Routine.seq_runs _ one (Routine.seq_runs _ two
    (Routine.seq_runs _ three four))).mono work_ ?_,out,?_⟩
  · rw [eq];exact space_
  intro i hi ne
  exact (res i ne).trans ((keep i).trans ((save i).trans (low i hi)))

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
