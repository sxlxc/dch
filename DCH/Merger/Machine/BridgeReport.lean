module

public import DCH.Merger.Machine.BridgeStart

/-! Output-sensitive public completion of a two-source replacement
whose old union point disappears. The caller has saved its two
neighbors before replacing the source shells. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def reportProgram : Routine R F := .seq 5 (pubStart.code 5) publish
def reportCost (n : ℕ) := pubStart.cost+1+publishCost n

theorem removed_report {I : Inputs} {d : Bool} {p : Point} {L pre post : List Point}
    (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (s : Mem) (loc : Point→ℕ) (was : Storage)
    (prior : Doubly was (I.visible.map loc))
    (saved : ∀ q∈pre++post,∀ f : Fin 9,f=1 ∨ f=6 → read s.heap (loc q) f=read was (loc q) f)
    (injective : Set.InjOn loc (upperVertices (I.replace d p L).points))
    (links : Incoming s.heap (I.replace d p L) loc)
    (source : ∀ q∈(I.replace d p L).visible,Nonempty (SourcePred s.heap (I.replace d p L) loc q))
    {A B : List Cell} {l r} (ap : A.map Cell.point=(I.replace d p L).left) (bp : B.map Cell.point=(I.replace d p L).right)
    (left : Thread s.heap l A) (right : Thread s.heap r B) (lr : s.reg 16=.ptr l) (rr : s.reg 17=.ptr r)
    (own : ∀ c∈A++B,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (lo : s.reg 1=Publish.encode loc pre.getLast?) (hi : s.reg 3=Publish.encode loc post.head?)
    (zero : s.reg 19=.scalar 0) (nil_ : s.reg 5=.nil) (empty : s.reg 2=.nil)
    (live : ∀ q∈(I.replace d p L).visible,loc q∈s.heap.keys) :
    let J := I.replace d p L
    let arc := I.report J
    ∃ res : CallResult (interface reportProgram).machine.State,
      (interface reportProgram).evaluates (reportProgram.state reportProgram.first s) res ∧ res.output=arc.map loc ∧
      res.time≤reportCost arc.length ∧ res.peak≤s.size+arc.length ∧
      res.state.heap=applyEdits s.heap (stitch (pre.getLast?.map loc) (post.head?.map loc) (arc.map loc)) ∧
      Doubly res.state.heap (J.visible.map loc) ∧ ∀ q∈arc,read res.state.heap (loc q) 2=some (.ptr (loc q)) := by
  let J := I.replace d p L
  let arc := I.report J
  have partition : J.visible=pre++arc++post := JoinDelete.chain_splice gone legal.union_shrinks
    (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) cut
  obtain ⟨t,ev,start,k⟩ := pubStart_exec legal.result loc links source (pre++arc) post partition hi ap bp left right lr rr nil_ own
  have boot := (pubStart.sound 5 ev).1
  have sz : t.size=s.size := congrArg (fun h => h.keys.card) k.1
  have prefix_ (u : Mem) (call : publish.Runs t u (publishCost arc.length) (t.size+arc.length)) :
      reportProgram.Runs s u (reportCost arc.length) (s.size+arc.length) := by
    simpa [reportProgram,reportCost,sz,Nat.add_assoc] using Routine.seq_runs 5 boot call
  obtain ⟨out,eval,out_,time,space,heap⟩ := publication loc injective links source pre arc post partition t k.1 start
    ((k.2 1 (by decide)).trans lo) ((k.2 3 (by decide)).trans hi) ((k.2 19 (by decide)).trans zero)
    ((k.2 5 (by decide)).trans nil_) ((k.2 2 (by decide)).trans empty) live reportProgram s _ _ prefix_
  have oldChain : Doubly was (pre.map loc++[loc p]++post.map loc) := by simpa [cut] using prior
  have newChain : J.visible.map loc=pre.map loc++arc.map loc++post.map loc := by simp [partition]
  have nd0 : J.visible.Nodup := (upperChain_increasing J.points).imp (fun h e => h.ne (congrArg Prod.fst e))
  have nd : (J.visible.map loc).Nodup := nd0.map_on
    (fun x hx y hy eq => injective (mem_upperChain.mp hx) (mem_upperChain.mp hy) eq)
  have unchanged (a : ℕ) (ha : a∈pre.map loc++post.map loc) (f : Fin 9) (field : f=1 ∨ f=6) :
      read s.heap a f=read was a f := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (show a∈(pre++post).map loc by simpa using ha);exact saved q hq f field
  have alive (a : ℕ) (ha : a∈pre.map loc++arc.map loc++post.map loc) : a∈s.heap.keys := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (newChain ▸ ha);exact live q hq
  obtain ⟨chain,flags⟩ := stitch_doubly_preserved oldChain unchanged (newChain ▸ nd) alive
  rw [List.getLast?_map,List.head?_map] at chain flags
  refine ⟨out,eval,out_,time,space,heap,?_,?_⟩
  · rw [heap,newChain];exact chain
  · intro q member;rw [heap];exact flags _ (List.mem_map_of_mem member)

end DCH.Merger.Physical.BridgeCode
