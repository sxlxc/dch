module

public import DCH.JoinDelete.JoinCreate
public import DCH.JoinDelete.ExtractorPairing
import Mathlib.Tactic

/-! The occurrence stack of every newly visible site is extended using the
current physical base pointer. Distinct sites have disjoint update regions
because the rows identify their unique coordinate payload. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.JoinFork
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice LocatorStack
open ExtractorMove (Mem Code)
open ExtractorInstall (PointsAt)
open scoped Classical

theorem stack_live {h b xs} (s : Stack h b xs) : ∀ i∈b::xs,i∈h.keys := by
  intro i member
  rcases List.mem_cons.mp member with rfl|mem
  · exact Finmap.mem_of_lookup_eq_some (fetch s.down.1).choose_spec.1
  · exact Finmap.mem_of_lookup_eq_some (fetch (s.bases _ mem)).choose_spec.1

theorem stack_extend {h k b xs} (s : Stack h b xs) (ext : Extends h k) : Stack k b xs :=
  s.transport fun i hi f => by
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp (stack_live s i hi)))
    simp [FingerTree.Code.read,lk,ext i row lk]

theorem points_nodup {d h S xs} (hull : JoinVisibility.HullList d h S xs) : (xs.map Cell.point).Nodup :=
  hull.points ▸ (upperChain_increasing S).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))

theorem independent_stacks {h d S xs slots} (hull : JoinVisibility.HullList d h S xs)
    (valid : ∀ c∈xs,Stack h c.base (slots c.point)) : Independent slots xs := by
  have identifies (c) (hc : c∈xs) (i) (hi : i∈region slots c) : PointsAt h i c.point := by
    have py := Chain.hasPayload hull.chain hc
    rcases List.mem_cons.mp hi with rfl|h
    · exact .inl ⟨c,rfl,rfl,py⟩
    rcases List.mem_cons.mp h with rfl|old
    · exact .inr ⟨c,rfl,rfl,py.2⟩
    exact .inl ⟨⟨i,c.base,c.point⟩,rfl,rfl,(valid c hc).bases i old,py.2⟩
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp (points_nodup hull))
  intro c e hc he neq i left right
  exact neq ((identifies c hc i left).unique (identifies e he i right))

theorem BatchFrame.level {h k slots xs node ys} (fr : BatchFrame h k slots xs) (s : Thread h node ys) :
    Thread k node ys :=
  ⟨s.forward.copy fun i _ => fr.fields i 1 (by decide) (by decide) (by decide),
    s.backward.copy fun i _ => fr.fields i 8 (by decide) (by decide) (by decide),s.unique,
    build_chain ys (s.forward.2.copy fun i _ => fr.fields i 1 (by decide) (by decide) (by decide)) (fun c hc => by
      obtain ⟨sh,row,lk,ex,ey⟩ := Chain.hasPayload s.cells hc
      obtain ⟨br,bk,xx⟩ := fetch ((fr.fields c.base 0 (by decide) (by decide) (by decide)).trans
        (show FingerTree.Code.read h c.base 0=some (.scalar c.point.1) by simp [FingerTree.Code.read,lk,ex]))
      exact ⟨(fr.fields _ 0 (by decide) (by decide) (by decide)).trans sh,br,bk,xx,
        by simpa [FingerTree.Code.read,bk,lk,ey] using (fr.fields c.base 1 (by decide) (by decide) (by decide))⟩)⟩

def stackArgs (src : Fin 16) : ExtractorMove.Code := ops [.assignment (.copy src 9),.read 9 1 0,.assignment (.clear 3)]
def attach (src : Fin 16) : Routine 16 9 := .seq 0 ((stackArgs src).code 0) (LocatorStack.batch.bank 6)

theorem attach_runs (src : Fin 16) (m : Mem) (d : Directory) (S : Finset Point) (xs : List Cell)
    (node : ℕ) (slots : Point→List ℕ) (th : Thread m.heap node xs) (hull : JoinVisibility.HullList d m.heap S xs)
    (valid : ∀ c∈xs,Stack m.heap c.base (slots c.point)) (fresh : ∀ c∈xs,c.addr∉c.base::slots c.point)
    (at_ : m.reg src=.ptr node) :
    ∃ n,(attach src).Runs m n (32*xs.length+25) m.size ∧ BatchFrame m.heap n.heap slots xs ∧
      (∀ c∈xs,After n.heap slots node c) ∧ n.reg 0=head xs ∧ ∀ j : Fin 16,10≤j.val → n.reg j=m.reg j := by
  have head_ : nextAt (xs.map Cell.addr) .nil=head xs := by cases xs <;> rfl
  have hd := th.forward.1
  rw [head_] at hd
  obtain ⟨row,lk,start⟩ := fetch hd
  let w := ((m.put 9 (.ptr node)).put 0 (head xs)).put 3 .nil
  have setup : (stackArgs src).exec m=some w := by
    simp [stackArgs,ops,Script.exec,Atom.exec,Assignment.eval,at_,w,Store.put,Function.update,lk,start]
  obtain ⟨v,run,arg,_,_,_,frame,done_⟩ := LocatorStack.batch_runs (Store.base (K:=6) w) xs slots .nil node
    (independent_stacks hull valid) (fun c hc => ⟨valid c hc,fresh c hc,(Chain.hasPayload th.cells hc).1⟩)
    th.forward.2 (by simp) (by change w.reg 0=_;simp [w,Store.put,Function.update,head_]) rfl rfl
  let n := v.extend (Store.extra (R:=10) (K:=6) w)
  have bank := LocatorStack.batch.bank_runs (Store.extra (R:=10) (K:=6) w) run
  rw [Store.extend_base] at bank
  refine ⟨n,(Routine.seq_runs 0 ((stackArgs src).sound 0 setup).1 bank).mono ?_ (by change max m.size m.size≤m.size;simp),
    frame,done_,arg.trans (by change w.reg 0=_;simp [w,Store.put,Function.update]),?_⟩
  · change 6+1+(32*xs.length+18)≤_;omega
  · intro j high;fin_cases j <;> first | exact False.elim (of_decide_eq_false (by decide) high) | rfl

end DCH.JoinDelete.Physical.JoinFork
