module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.WalkCut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open Dispatch Fusion
open scoped Classical

variable {s : State} {d : WindowData} {J I : Inputs} {G K : Finset Point}
    {old extra : ℕ} {xs : List SiteData} {side flip b : Bool} {pivot : Point}
    {L : List Point} {z : SiteData}

theorem TwoPhaseInput.open_walk (input : TwoPhaseInput s d J G old (z::xs) I K side pivot L flip extra)
    (tag : action z = .walk b) :
    ∃ p q l r w f n, w = front (xs.map SiteData.addr) ∧
      s.heap.lookup z.addr = some (siteRow z p q l r w) ∧
      Rep z.handle p q z.entries n z.storage ∧ z.splitterPhi = fastSplitter.openPhi z.entries n ∧
      ∀ u, Popped (Phase.ready s w) u z p q l r w →
        ProbeFrame u (d.lane z.polarity) z p q l r w f ∧
        (Walk.target u z b = .nil ∨ Nonempty (WalkCut z b (Walk.target u z b))) := by
  obtain ⟨op,cut⟩ := input.walk_cut List.mem_cons_self tag
  obtain ⟨p,q,l,r,w,f,eq,hd,frame⟩ := input.toOpenedFrame.probe_frame
  obtain ⟨⟨_,_,_,_,_,_,row,lo,hi⟩,_⟩ := input.rows
  have pos : (low (Phase.ready s w)).reg 0 = .ptr z.addr :=
    (Phase.prepare_runs (show s.reg (port 0) = .ptr z.addr from input.head) hd).2.2.2.2
  obtain ⟨v,go,bank,hp,ptr,tail,flag,root,code⟩ :=
    popAndClassifyRoutine_runs pos hd lo hi
  have tree := (frame v ⟨hp,bank,ptr,tail,flag,root,code,go.output_size⟩).tree
  rw [op,ite_eq_right (by decide : ¬ false = true)] at tree
  obtain ⟨n,rep,phi⟩ := tree
  exact ⟨p,q,l,r,w,f,n,eq,hd,rep,phi,fun u pop =>
    ⟨frame u pop,by rw [pop.target (input.sites z List.mem_cons_self).separate];exact cut⟩⟩

/-- At a nonempty stop the site supplies its own target. Its residual
splitter represents precisely the suffix beyond the first target cache. -/
theorem TwoPhaseInput.walk_runs (input : TwoPhaseInput s d J G old (z::xs) I K side pivot L flip extra)
    (tag : action z = .walk b) (hit : Walk.target s z b ≠ .nil) :
    ∃ p q l r w, ∃ f : Heap, w = front (xs.map SiteData.addr) ∧
      s.heap.lookup z.addr = some (siteRow z p q l r w) ∧
      ∀ u, Popped (Phase.ready s w) u z p q l r w →
        ∃ t k, ∃ y : SiteData, ∃ i j m, (walkSiteRoutine b).Runs (Walk.aimed u z b) t k u.size ∧
          saved t = saved (Walk.aimed u z b) ∧
          (low t).reg 0 = .ptr z.addr ∧ Split t.heap y.storage (f.insert z.addr (siteRow y i j l r w)) ∧
          Rep y.handle i j y.entries m y.storage ∧ y.inner.Sublist z.inner ∧
          y.inner.length < z.inner.length ∧ k + 32 + siteReserve y ≤ siteReserve z := by
  obtain ⟨p,q,l,r,w,f,n,eq,hd,tree,phi,frame⟩ := input.open_walk tag
  refine ⟨p,q,l,r,w,f,eq,hd,?_⟩
  intro u pop
  obtain ⟨data,key⟩ := frame u pop
  obtain ⟨cut⟩ := key.resolve_left (by rw [pop.target (input.sites z List.mem_cons_self).separate];exact hit)
  obtain ⟨t,k,a,i,m,g,j,run,bank,head,sp,rep,len,paid⟩ :=
    walkSiteRoutine_runs (Walk.aimed_pos pop.ptr b) data.head
      ((Walk.aimed_keep _ _ _ _ (by decide)).trans data.cur)
      ((Walk.aimed_target ..).trans cut.target_eq) cut.live cut.first
      tree data.split phi cut.cut cut.length cut.rest cut.size
  rw [Walk.aimed_keep _ _ _ _ (by decide),data.tail] at sp
  exact ⟨t,k,_,i,j,m,run,bank,head,sp,rep,cut.sub,by omega,by omega⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
