module

public import DCH.JoinDelete.ForkCascade
import Mathlib.Tactic

/-! During an extractor move the child's return packet has no consumer.
The checked child can suppress the packet and return its detached occurrence.
Following that occurrence back to the parent restores the scan continuation
and permits immediate reclamation of the occurrence. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorMove
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice ForkPath
open scoped Classical

def loadBelow : Code := load 10 5 2
def reloadParent : Code := ops [.read 2 4 10,.read 10 2 9,.read 9 3 12,.read 9 4 11,
  .read 9 1 15,.assignment (.clear 13),.assignment (.copy 11 14)]
def moveChild (Q : Routine 16 9) : Routine 16 9 :=
  .seq 0 (loadBelow.code 0) (.seq 0 Q (.seq 0 (reloadParent.code 0) unwind))

/-- The protected parent header and its shell can be reached from the
old occurrence even when the recursive call uses every register. -/
structure ReturnLinks (h : Storage) (c : Cell) (below parent child owner : ℕ) (outer : List Cell) : Prop where
  upward : FingerTree.Code.read h below 4=some (.ptr c.addr)
  header : FingerTree.Code.read h c.addr 2=some (.ptr parent)
  left : FingerTree.Code.read h parent 3=some (.ptr child)
  right : FingerTree.Code.read h parent 4=some (.ptr owner)
  first : FingerTree.Code.read h parent 1=some (head outer)
  downward : FingerTree.Code.read h c.addr 5=some (.ptr below)

theorem View.unwind_move {d h outer X owner child parent below c}
    (view : View h outer X owner) (nd : (outer.map Cell.point).Nodup) (hc : c∈outer)
    (links : ReturnLinks h c below parent child owner outer) (detached : Detached d h c.point below) :
    View (unwound h c.addr below) outer X owner := by
  obtain ⟨r,lk,_⟩ := fetch links.header
  have fr : Preserves h (setField h c.addr 5 .nil) 5 := by simpa [setField,lk] using (Preserves.edit lk (5 : Fin 9) .nil)
  have stored := fr.chain (by decide : (0 : Fin 9)≠5) (by decide : (1 : Fin 9)≠5) (by decide : (1 : Fin 9)≠5) view.chain
  have diff : c.addr≠below := by
    intro eq
    have bad := (eq ▸ links.downward : FingerTree.Code.read h below 5=some (.ptr below)).symm.trans detached.bottom
    cases bad
  have apart (q : Cell) (hq : q∈outer) : q.addr≠below ∧ q.base≠below := by
    refine ⟨fun eq => ?_,base_not_shell (Chain.hasPayload view.chain hq).2 detached.payload⟩
    have same := shell_same (Chain.hasPayload view.chain hq) detached.payload eq
    have unique : q=c := List.inj_on_of_nodup_map nd hq hc same
    exact diff (unique ▸ eq)
  have held : Chain (unwound h c.addr below) 1 outer := by
    apply build_chain
    · apply (chain_fields stored).erase
      intro bad
      obtain ⟨q,hq,hits⟩ := List.mem_map.mp bad
      exact (apart q hq).1 hits
    · intro q hq;exact (Chain.hasPayload stored hq).erase (apart q hq).1 (apart q hq).2
  refine ⟨held,fun q hq => ?_⟩
  obtain ⟨row,base,which⟩ := view.owns q hq
  have same : FingerTree.Code.read (unwound h c.addr below) q.base 2=some (row 2) := by
    rw [unwound,show FingerTree.Code.read ((setField h c.addr 5 .nil).erase below) q.base 2=
      FingerTree.Code.read (setField h c.addr 5 .nil) q.base 2 from by simp [FingerTree.Code.read,Finmap.lookup_erase_ne (apart q hq).2],
      fr.2 _ _ (by decide : (2 : Fin 9)≠5)]
    simp [FingerTree.Code.read,base]
  obtain ⟨record,l,field⟩ := fetch same
  exact ⟨record,l,field ▸ which⟩

/-- A smaller checked call with an in-place return protocol. The caller's
space cap suffices even if the child's exposed hull is long. -/
def InPlace (Q : Routine 16 9) (step : PhysicalStep σ) (live : Point→Bool) (d : Directory)
    (cap node below : ℕ) (h : Storage) (a : TraversalState σ) (p : Point)
    (out : Storage→TraversalState σ→Prop) :=
  ∀ m : Mem,m.heap=h → m.size≤cap → m.reg 0=.ptr (d.base p) → m.reg 1=.ptr node → m.reg 2=.ptr below →
    ∃ n b,Q.Runs m n (clock b-clock a) cap ∧ clock a≤clock b ∧ step a p b (newlyVisible a.store b.store) ∧
      Removal live a.store b.store p ∧ n.reg 2=.ptr below ∧ Detached d n.heap p below ∧ out n.heap b

/-- Compile a full-register recursive child into the extractor scan. Its
twenty-four controller instructions are charged once per moved point. -/
theorem moveChild_full {σ Q} {step : PhysicalStep σ} {rep live d cap node owner parent X outer}
    (bases : ∀ c∈outer,c.base=d.base c.point) (unique : (outer.map Cell.point).Nodup)
    (site : ∀ h a c,c∈outer → rep h a → View h outer X owner → c.point∈vertexFinset a.store →
      ∃ below,FingerTree.Code.read h c.addr 5=some (.ptr below) ∧
        InPlace Q step live d cap node below h a c.point (fun k b =>
          ReturnLinks k c below parent node owner outer ∧ View k outer X owner ∧ rep (unwound k c.addr below) b)) :
    FullChild (moveChild Q) step rep live clock 24 cap node owner X outer := by
  intro m a c hc state view size hit base child saved
  obtain ⟨below,dn,call⟩ := site _ _ _ hc state view hit
  obtain ⟨row,lk,sl⟩ := fetch dn
  let u := m.put 2 (.ptr below)
  have init : loadBelow.exec m=some u := by simp [loadBelow,load,Script.exec,Atom.exec,saved.cursor,lk,sl,u]
  obtain ⟨k,b,go,mon,path,del,ret,detached,links,post,done_⟩ := call u rfl size (base.trans (congrArg Word.ptr (bases c hc))) child (by simp [u,Store.put])
  obtain ⟨old,lkOld,up⟩ := fetch links.upward
  obtain ⟨p,lkP,hdr⟩ := fetch links.header
  obtain ⟨r,lkR,left⟩ := fetch links.left
  have right := by simpa [FingerTree.Code.read,lkR] using links.right
  have first := by simpa [FingerTree.Code.read,lkR] using links.first
  let w := (((((((k.put 10 (.ptr c.addr)).put 9 (.ptr parent)).put 12 (.ptr node)).put 11 (.ptr owner)).put 15 (head outer)).put 13 .nil).put 14 (.ptr owner))
  have back : reloadParent.exec k=some w := by
    simp [reloadParent,ops,Script.exec,Atom.exec,Assignment.eval,ret,lkOld,up,lkP,hdr,lkR,left,right,first,w,Store.put,Function.update]
  let n := popped w c.addr below
  have port : Saved n c node owner (head outer) := by
    constructor <;> simp [n,popped,w,Store.put,Function.update]
  obtain ⟨pop,_⟩ := unwind_runs w c.addr below (by simp [w,Store.put,Function.update]) ret
    (Finmap.mem_of_lookup_eq_some lkP) (Finmap.mem_of_lookup_eq_some lkOld)
  refine ⟨n,b,_,(Routine.seq_runs 0 (loadBelow.sound 0 init).1 (Routine.seq_runs 0 go (Routine.seq_runs 0 (reloadParent.sound 0 back).1 pop))).mono ?_ ?_,
    mon,done_,post.unwind_move unique hc links detached,path,del,port⟩
  · change 1+1+(clock b-clock a+1+(14+1+6))≤_;omega
  · have bound := go.output_size
    change max m.size (max cap (max k.size k.size))≤cap;omega

/-- A concrete ordinary fork implements the smaller in-place call using
its actual raw deletion and every nested tombstone cleanup. -/
theorem ordinary_inPlace {σ Q M} {ops : Operations σ} {left right d live rep cap}
    (native : Replace M ops d rep cap) (l r : Form)
    {h side c sibling time units cache loc v node childNode below dir pre post tag}
    (forest : Storage→TraversalState σ→Prop)
    (site : ∀ m : Mem,m.heap=h → m.size≤cap → m.reg 0=.ptr (d.base v.point) → m.reg 1=.ptr node → m.reg 2=.ptr v.addr →
      Site Q left right d live rep cap m side c sibling time units cache loc v node childNode below dir pre post tag)
    (reopen : ∀ b k, Replaced rep d side sibling dir node pre post v ⟨forkAt side c sibling cache loc,time,units⟩ b k →
      forest (setField (setField k node 6 (ptr (headAddr post))) node 7 (.ptr v.addr)) b)
    (extend_ : ∀ k z b, Extends k z → forest k b → forest z b)
    (opened : OpenSites Q left right d live rep forest cap node pre post v) :
    InPlace (checkedMode false Q M (resume Q M)) (CheckedRun ops live (.branch false l r) left right) live d cap
      node v.addr h ⟨forkAt side c sibling cache loc,time,units⟩ v.point forest := by
  intro m heap size base root slot
  let cert : PhysicalStep σ := fun _ _ _ _ => True
  have ready := (resume_raw native opened).withCertificate (cert:=cert) fun _ _ _ _ _ _ _ _ _ => trivial
  obtain ⟨n,b,go,mon,path,del,_,_,old,valid,detached,_⟩ := checked_mode_history false native
    (site m heap size base root slot) forest reopen extend_ cert ready l r
      (fun b => cap+(newlyVisible (c.store∪sibling.store) b.store).length)
      (fun k b _ _ sz => Nat.add_le_add_right sz _)
  exact ⟨n,b,go.mono (Nat.sub_le ..) (max_le le_rfl le_rfl),mon,path,del,old,detached,valid⟩

end DCH.JoinDelete.Physical.ExtractorMove
