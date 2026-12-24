module
public import DCH.Unified.Merger.DisjointCoreFront.Disconnect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

def stageCleared (b low : Bool) : Routine R_front 10 :=
  .seq (Fin.castAdd spare (8 : Fin 35)) disconnectRoutine ((stage b low).bank spare)

variable {b low : Bool} {r k : ℕ} {h f : Heap} {s : Store R_front 10}
  {I J : Inputs} {K G : Finset Point} {u : Point → ℕ} {p : Point}
  {d : Directory} {xs : List Point}

/-- Disconnect the pivot before the three releases. The resulting packet
is still detached. The intermediate state records the exact bypass fields
immediately before the hardware frees the pivot. -/
theorem stageCleared_runs (rep : DraftRep d r I K u k h)
    (full : ∀ x, Graph x r h → Logical x I K u → x.Anchored)
    (edit : PerturbedEdit I K b p xs J G low) (part : Split s.heap h f)
    (root : (wide s).reg 9 = .ptr r) (cur : (wide s).reg 0 = .ptr (u p))
    (input : Supplied d f ((wide s).reg 1) low xs) :
    ∃ t w y a, (stageCleared b low).Runs s t (87*xs.length+1892)
      (C_core*volume I + f.keys.card + 3*xs.length) ∧
      w.keys = h.keys ∧ DraftRep d r I K u k w ∧ Graph y r w ∧ Logical y I K u ∧
      Located y b a ∧ Readable w a ∧ a.pivot.addr = u p ∧ Isolated y w a.pivot ∧
      Staged d b low xs w f (.ptr r) a (wide t) := by
  obtain ⟨v,w,y,a,_,_,one,zero,pkt,nine,sp,keys,mid,graph,logic,located,read,addr,pt,base,safe,_⟩ :=
    disconnectRoutine_runs rep full edit part cur
  obtain ⟨q,two,out⟩ := stagePrepared_runs (s:=wide v) edit sp read
    (by rw [zero,cur,addr]) pt base (by rw [pkt];exact input)
  rw [nine,root] at out
  let ext := v.extra (R:=35) (K:=spare)
  have go := (stage b low).bank_runs ext two
  rw [show (wide v).extend ext = v from Store.extend_base _] at go
  refine ⟨_,w,y,a,(Routine.seq_runs _ one go).mono (by omega) ?_,keys,mid,graph,logic,
    located,read,addr,safe,?_⟩
  · change max s.size (v.size + 3*xs.length) ≤ _
    rw [Store.size,Store.size,part.size,sp.size,keys]
    have := rep.live_space
    omega
  rw [show wide (q.extend ext) = q from Store.base_extend ..]
  exact out

end DCH.Unified.Merger.DisjointCoreFront
