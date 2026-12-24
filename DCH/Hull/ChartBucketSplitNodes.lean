module

public import DCH.Hull.ChartBucketSplitDispatch
import Mathlib.Tactic

/-! Every reference in the overflow log names a page in the final
hierarchy. The fresh root is required precisely when the old root
splits. The sibling range follows from the allocator count invariant. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter BTree Kinetic
open Sentinels.Symbolic.RecordKeys (Row)
open Sentinels.Symbolic (Leaf)
open scoped Classical

section
open BTree.Addressed

theorem parent_scope (g : ℕ) (x : ℝ) (parent fresh : ℕ) (h : ℕ) (t : Tree h) :
    let z := (grow g x parent fresh h t).ret
    ∀e∈z.events,e.parent∈labels h t ∨ e.parent=parent ∧ z.result.extra=1 := by
  induction h generalizing parent fresh with
  | zero => by_cases eq : x=t.2 <;> by_cases lt : x<t.2 <;> simp [grow,eq,lt]
  | succ h ih =>
    let c := (Directory.seek x t.2.dir []).ret
    let z := (grow g x t.1 fresh h c.entry.data).ret
    let up := (t.2.repair g c (z.result.map (entry h))).ret
    have sub (e : Addressed.Event) (he : e∈z.events) : e.parent∈labels (h+1) t := by
      rcases ih t.1 fresh c.entry.data e he with below|⟨eq,_⟩
      · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c.entry,focused h t x,below⟩)
      · exact List.mem_cons.mpr (Or.inl eq)
    change ∀e∈(Addressed.attach t.1 parent z up).events,e.parent∈labels (h+1) t ∨
      e.parent=parent ∧ (Addressed.attach t.1 parent z up).result.extra=1
    cases up with
    | one => exact fun e he => Or.inl (sub e he)
    | two a b =>
      intro e he
      rcases List.mem_cons.mp he with rfl|mem
      · exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inl (sub e mem)

theorem named_pages {g} (hg : 2≤g) (s : State) (valid : s.Valid g) (x : ℝ)
    (e : Addressed.Event) (hit : e∈(Addressed.add g x s).ret.2) :
    ∀j∈[e.old,e.sibling,e.parent], j∈(Addressed.add g x s).ret.1.root.labels := by
  have old := (add_valid hg x s valid).2
  have min_ := (add_shape hg s valid x).allocated _ hit
  cases s with | mk root f =>
    cases root with
    | empty => exact (List.not_mem_nil hit).elim
    | live h t =>
      let z := (grow g x f (f+1) h t).ret
      let out := (Addressed.add g x ⟨.live h t,f⟩).ret.1.root
      change e∈z.events at hit
      have result (i : ℕ) : out.labels.count i =
          (forest h z.result).count i + if z.result.extra=1 ∧ f=i then 1 else 0 := by
        change (match z.result with | .one b => Root.live h b | .two a b => .live (h+1) (pair f a b)).labels.count i = _
        have get (k : Tree h) : (entry h k).data=k := by cases h <;> rfl
        cases z.result <;> simp [Root.labels,Addressed.labels,pair,BTree.Store.entries,Directory.link,Directory.page,Page.entries,
          get,List.count_cons,forest,Growth.elems,Growth.extra,beq_iff_eq,Nat.add_comm]
      intro j mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact old _ (event_scope g x f (f+1) h t _ (List.mem_map_of_mem hit))
      rcases List.mem_cons.mp mem with rfl|mem
      · have low : f+1≤e.sibling := min_
        have high : e.sibling<z.fresh := (siblings hg t valid.1 f (f+1) x).2 _ hit
        have count := (Addressed.identity hg t valid.1 f (f+1) x).2 e.sibling
        change (forest h z.result).count e.sibling=(labels h t).count e.sibling+
          (if f+1≤e.sibling ∧ e.sibling<z.fresh then 1 else 0) at count
        apply List.count_pos_iff.mp
        rw [result,count,ite_eq_left (And.intro low high)]
        omega
      · obtain rfl := List.mem_singleton.mp mem
        rcases parent_scope g x f (f+1) h t _ hit with prior|⟨eq,extra⟩
        · exact old _ prior
        · apply List.count_pos_iff.mp
          change z.result.extra=1 at extra
          rw [result,ite_eq_left (And.intro extra eq.symm)]
          omega

end

variable {c : Config} {epoch : Epoch} {q h : Rows 6} {fb : Row} {m : Fleet} {w : Word}

theorem event_nodes (large : 256≤c.exponent) (x : Leaf) (logical : Packet.Current c epoch) :
    ∀e∈(changed c epoch x).events,∀j∈[e.old,e.sibling,e.parent],
      j∈(staged c epoch x).tree.root.nodes := by
  obtain ⟨η,⟨p⟩,equal⟩ := (logical.and (Sentinels.Symbolic.put_real c.tag (degree c.exponent) x epoch.tree).2).exists
  let v := p.state
  have keys : epoch.tree.real c.tag η=v.shadow.endpoints := congrArg (fun z => z.endpoints) v.state
  have fields : epoch.tree.table c.tag η=v.shadow.extents := congrArg (fun z => z.extents) v.state
  rw [keys,fields] at equal
  have edit := Addressed.putExtent_ok (epoch_parameters large).1 (x.value c.tag η)
    v.shadow.endpoints v.sound.tree v.shadow.extents v.sound.fields
  have eq := congrArg (fun z => z.ret.1) equal
  rw [edit.1] at eq
  intro e he j hj
  have member : e.real c.tag η∈(Addressed.add (degree c.exponent) (x.value c.tag η) v.shadow.endpoints).ret.2 := by
    rw [eq]
    exact List.mem_map_of_mem he
  have live := named_pages (epoch_parameters large).1 _ v.sound.tree _ _ member j hj
  rw [eq] at live
  exact (Sentinels.Symbolic.Root.nodes_real c.tag η (staged c epoch x).tree.root) ▸ live

end DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
