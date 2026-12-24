module

public import DCH.Merger.Machine.BridgeEntry
public import DCH.Merger.Machine.CreatedLocators

/-! Installing an incoming bridge takes two backlink reads and one
write to the stable right handle. All source links, public visibility
marks and coordinate payloads are preserved. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def putField (base : Reg) (f : Fin 9) (value : Reg) : Code := .atom (.write base f value)

theorem putField_exec {s : Mem} {b v : Reg} {f : Fin 9} {a} (base : s.reg b=.ptr a) (live : a∈s.heap.keys) :
    (putField b f v).exec s=some {s with heap:=setField s.heap a f (s.reg v)} := by
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  simp [putField,Script.exec,Atom.exec,base,lk,setField]

def install : Code := .seq (load 0 2 30) (.seq (load 1 2 31) (putField 31 5 30))

theorem install_pair {s : Mem} {a b la lb : ℕ} (left : s.reg 0=.ptr a) (right : s.reg 1=.ptr b)
    (oldLeft : read s.heap a 2=some (.ptr la)) (oldRight : read s.heap b 2=some (.ptr lb)) (live : lb∈s.heap.keys) :
    ∃ u,install.exec s=some u ∧ u.heap=setField s.heap lb 5 (.ptr la) ∧
      read u.heap lb 5=some (.ptr la) ∧ (∀ k f,k≠lb ∨ f≠5 → read u.heap k f=read s.heap k f) ∧
      ∀ k,k≠30 → k≠31 → u.reg k=s.reg k := by
  let t := s.put 30 (.ptr la)
  let m := t.put 31 (.ptr lb)
  let u : Mem := {m with heap:=setField s.heap lb 5 (.ptr la)}
  have a_ : (load 0 2 30).exec s=some t := read_exec left oldLeft
  have b_ : (load 1 2 31).exec t=some m := read_exec right oldRight
  have w : (putField 31 5 30).exec m=some u := putField_exec (by simp [m,Store.put]) live
  refine ⟨u,by simp [install,Script.exec,a_,b_,w],rfl,by simp [u,set_read live],?_,fun k n30 n31 => (Function.update_of_ne n31 ..).trans (Function.update_of_ne n30 ..)⟩
  intro k f h
  simp [u,set_read live,not_and_or.mpr h]

def findAndInstall : Routine R F := .seq 5 findBridge (install.code 5)

/-- The register program returns the actual shell locators and populates
the public incoming edge directly on the right endpoint's stable handle. -/
theorem Layout.install_runs {e : ExecutedSearch} (P : Layout e) {s : Mem} (rows : P.Rows s.heap) (E : P.Event s)
    (loc : Point → ℕ)
    (left : ∀ i<e.A.length,read s.heap (P.l.cell i).addr 2=some (.ptr (loc (P.l.cell i).point)))
    (right : ∀ i<e.B.length,read s.heap (P.r.cell i).addr 2=some (.ptr (loc (P.r.cell i).point)))
    (live : ∀ i<e.B.length,loc (P.r.cell i).point∈s.heap.keys) :
    let l := P.l.cell e.result.final.left.atIndex
    let r := P.r.cell e.result.final.right.atIndex
    ∃ u,findAndInstall.Runs s u (setup.cost+1+walkBudget (e.departed.length+1)+1+install.cost) s.size ∧
      u.heap=setField s.heap (loc r.point) 5 (.ptr (loc l.point)) ∧
      BridgeContacts e.U e.V l.point r.point (edgeSlope l.point r.point) ∧
      u.reg 0=.ptr l.addr ∧ u.reg 1=.ptr r.addr := by
  obtain ⟨t,boot,heap,at_,go⟩ := P.enter rows E
  obtain ⟨u,walk_,hu,ax,_,valid⟩ := P.walk_runs _ (heap ▸ rows) at_ e.valid go e.result_spec.1
  have same := hu.trans heap
  have li := valid.1.2.trans_le valid.2.2.1
  have ri := valid.2.2.2.1.2.trans_le valid.2.2.2.2.2
  obtain ⟨v,write,hw,_,_,save⟩ := install_pair ax.left.cursor ax.right.cursor
    (same ▸ left _ li) (same ▸ right _ ri) (same ▸ live _ ri)
  have ⟨st,sz⟩ := setup.sound 5 boot
  have usz : u.size=s.size := congrArg (fun h => h.keys.card) same
  have scan : findBridge.Runs s u (setup.cost+1+walkBudget (e.departed.length+1)) s.size := by
    simpa [findBridge,sz,ExecutedSearch.departed,e.result_spec.2.tests] using Routine.seq_runs 5 st walk_
  have entire := Routine.seq_runs 5 scan (install.sound 5 write).1
  exact ⟨v,by simpa [findAndInstall,usz] using entire,hw.trans (by rw [same]),
    by simpa only [P.l.position li,P.r.position ri] using e.result_spec.2.contact,
    (save 0 (by decide) (by decide)).trans ax.left.cursor,(save 1 (by decide) (by decide)).trans ax.right.cursor⟩

end DCH.Merger.Physical.BridgeCode
