module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkedFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {y : Store R_win 10} {core : Heap} {ps : MarkList}

theorem marked_flag {τ : Params} {A : Inputs} {U : Finset Point} {view : SpliceView}
    (graph : Graph x r h) (tst : TestCase x b a lo hi τ A U view)
    (fresh : view.fresh = (ps.map Prod.snd).map (TaggedPoint.eval τ))
    (owns : ∀ q ∈ ps.map Prod.snd, ∀ c ∈ x.cuts b,
      winnerWord x lo a.pivot hi q = .ptr c.addr ↔ Above τ c q) :
    flag x a lo hi ps = true ↔ FreshHit x b a τ view := by
  have mp := tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
  rw [flag_iff,choice_word graph (inAll mp)]
  constructor
  · rintro ⟨i,eq,q,mq,hit⟩
    have owner : a.pivot.shortcut = some i := by
      cases e : a.pivot.shortcut <;> simp [e,optPtr] at eq ⊢
      exact eq
    have mem := graph.shortcut _ (inAll mp) _ owner
    rw [lane_side graph mp] at mem
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mem
    obtain ⟨k,ev,high⟩ := (owns q mq c mc).mp hit
    exact ⟨c,mc,owner,k,ev,_,fresh.symm ▸ List.mem_map_of_mem mq,high⟩
  rintro ⟨c,mc,link,k,ev,q,mq,hit⟩
  rw [fresh] at mq
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mq
  exact ⟨_,by rw [link];rfl,z,mz,(owns _ mz c mc).mpr ⟨k,ev,hit⟩⟩

theorem releaseMarked_runs
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : AfterLink x a lo hi xs s t (scrubIncident v (tab a.pivot)) w (saved ∪ f))
    (part : Split t.heap core (retained x a ∪ (saved ∪ f))) (frame : MarkedFrame x a lo hi r t tab core)
    (model : CleanSplice D r I K u cost b p xs J G false pkt h f x a lo hi y)
    (edit : PerturbedEdit I K b p xs J G false) (chords : Chords x b) :
    ∃ z g gone, retireMarked.Runs t z 36 t.size ∧ Split z.heap g (retained x a ∪ (saved ∪ f)) ∧
      Clipped r x b gone t z core g ∧
      (gone.Nonempty → xs = []) ∧
      ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset := by
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  obtain ⟨_,link⟩ := post.linked
  obtain ⟨_,vs,_,_,pts,_,bit⟩ := link.result
  let ps := payload (vs.map (assigned x lo a.pivot hi))
  have eq : ps.map Prod.snd = packet false b xs := by
    rw [← model.plan.side,← pts];simp only [ps,payload,List.map_map];rfl
  have exact_ := marked_expiry model edit eq
  obtain ⟨τ,⟨view,tst,fresh⟩,owns,remove⟩ :=
    ((splice_geometry model edit).and ((allOwners model edit).and exact_)).exists
  rw [← eq] at fresh owns
  obtain ⟨z,g,go,sp,clip⟩ := retireMarked_runs frame.ready part live.graph tst
    (marked_flag live.graph tst fresh owns) bit
  rw [← remove] at clip
  exact ⟨z,g,_,go,sp,clip,fun m => ((safe_removal model edit chords exact_).2.1 m).1,exact_⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
