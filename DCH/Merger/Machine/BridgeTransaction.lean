module

public import DCH.Merger.Machine.BridgeStitch

/-! Native local publication and persistent repair, performed on the
very same output packet. Reclamation by the caller removes exactly
the temporary spine and leaves the patched stable handles. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open Publish (Allocated)
open scoped Classical

def enterStitch : Code := .seq (assign (.copy 1 33)) (.seq (assign (.copy 2 0)) (.seq (assign (.clear 1)) checkEnd))

def sew : Routine R F := .seq 5 (enterStitch.code 5) (.seq 5 stitchLoop (footStep.code 5))

def sewCost (n : ℕ) := enterStitch.cost+1+(stitchCost n+1+footStep.cost)

theorem sew_runs {P : Routine R F} {base : Storage} {s : Mem} {ids xs} {l r : Option ℕ} (al : Allocated base s.heap ids)
    (ns : Nodes (interface P) s.heap (s.reg 2) ids xs) (lv : ∀ a∈l.toList++xs++r.toList,a∈base.keys)
    (lo : s.reg 1=name l) (hi : s.reg 3=name r) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ u,sew.Runs s u (sewCost xs.length) s.size ∧ Allocated (applyEdits base (stitch l r xs)) u.heap ids ∧
      Nodes (interface P) u.heap (u.reg 2) ids xs := by
  let b := ((s.put 33 (s.reg 1)).put 0 (s.reg 2)).put 1 .nil
  let t := b.put 18 (.scalar (if s.reg 2=.nil then 0 else 1))
  have warm : enterStitch.exec s=some t := by
    simp only [enterStitch,Script.exec,assign,Atom.exec,Assignment.eval,Option.bind_some]
    exact checked b
  have flag : collecting t := by simp [collecting,t,b,Store.put,Function.update]
  obtain ⟨v,loop,close,head_⟩ := stitch_loop (P:=P) (s:=t) al (List.Subset.refl _) ns lv lo hi rfl nil_ zero flag
  have ⟨w,sz⟩ := enterStitch.sound 5 warm
  have ⟨last,sv⟩ := footStep.sound 5 close
  have pair := Routine.seq_runs 5 loop last
  have out := Routine.seq_runs 5 w pair
  obtain ⟨reclaim,look⟩ := mirror_list al _ (stitch_live base l r xs lv)
  have output := nodes_same P ns look
  let u : Mem := {v with heap:=applyEdits s.heap (stitch l r xs)}
  have baseSize : v.size ≤ s.size := loop.output_size
  exact ⟨u,out.mono le_rfl (by rw [sz];omega),reclaim,head_ ▸ output⟩

theorem nodes_port {P Q : Routine R F} {h : Storage} {w ids xs} (ns : Nodes (interface P) h w ids xs) :
    Nodes (interface Q) h w ids xs := by
  induction ns with
  | nil => exact .nil
  | cons live val _ rest => exact .cons live val rest

def publish : Routine R F := .seq 5 collectProgram sew
def publishCost (n : ℕ) := checkEnd.cost+1+(n*(emitCost+2)+1)+1+sewCost n

theorem publication {I : Inputs} {base : Storage} (loc : Point→ℕ)
    (injective : Set.InjOn loc (upperVertices I.points)) (links : Incoming base I loc)
    (source : ∀ q∈I.visible,Nonempty (SourcePred base I loc q)) (pre arc post : List Point)
    (eq : I.visible=pre++arc++post) (s : Mem) (heap : s.heap=base)
    (cur : s.reg 0=Publish.encode loc (pre++arc).getLast?) (lo : s.reg 1=Publish.encode loc pre.getLast?)
    (hi : s.reg 3=Publish.encode loc post.head?) (zero : s.reg 19=.scalar 0) (nil_ : s.reg 5=.nil)
    (empty : s.reg 2=.nil) (live : ∀ q∈I.visible,loc q∈base.keys) :
    ∀ (P : Routine R F) (init : Mem) (time space : ℕ),
    (∀ u,publish.Runs s u (publishCost arc.length) (s.size+arc.length) → P.Runs init u time space) →
    let l := pre.getLast?.map loc
    let r := post.head?.map loc
    let patch := applyEdits base (stitch l r (arc.map loc))
    ∃ res : CallResult (interface P).machine.State,
      (interface P).evaluates (P.state P.first init) res ∧ res.output=arc.map loc ∧
      res.time≤time ∧ res.peak≤space ∧ res.state.heap=patch := by
  intro P init w peak embed
  let l := pre.getLast?.map loc
  let r := post.head?.map loc
  have lower : s.reg 1=name l := by simpa [l,name,Publish.encode,Option.map_map,Function.comp_def] using lo
  have upper : s.reg 3=name r := by simpa [r,name,Publish.encode,Option.map_map,Function.comp_def] using hi
  have alive (a) (ha : a∈l.toList++arc.map loc++r.toList) : a∈base.keys := by
    rcases List.mem_append.mp ha with left|right
    · rcases List.mem_append.mp left with ll|mem
      · obtain ⟨q,m,rfl⟩ := Option.mem_map.mp (Option.mem_toList.mp ll)
        exact live q (eq ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? m)))
      · obtain ⟨q,m,rfl⟩ := List.mem_map.mp mem
        exact live q (eq ▸ List.mem_append_left _ (List.mem_append_right _ m))
    · obtain ⟨q,m,rfl⟩ := Option.mem_map.mp (Option.mem_toList.mp right)
      exact live q (eq ▸ List.mem_append_right _ (List.mem_of_mem_head? m))
  obtain ⟨t,ids,scan,al,ns,s1,s3,s5,s19⟩ := publish_local loc injective links source pre arc post eq s heap cur lo zero nil_ empty
  obtain ⟨u,join_,alloc,packet⟩ := sew_runs al ns alive (s1.trans lower) (s3.trans upper) (s5.trans nil_) (s19.trans zero)
  have both : publish.Runs s u (publishCost arc.length) (s.size+arc.length) := by
    have b := Routine.seq_runs 5 scan join_
    apply b.mono _ (max_le le_rfl scan.output_size)
    simp [publishCost]
  obtain ⟨last,halt,trace⟩ := embed u both
  obtain ⟨c,time,space⟩ := trace.call halt
  let done_ := P.state last u
  let out := applyEdits base (stitch l r (arc.map loc))
  let res : CallResult (interface P).machine.State := ⟨{done_ with heap:=out},arc.map loc,c.time,c.space⟩
  refine ⟨res,⟨done_,c,⟨ids,nodes_port packet,alloc.nodup,?_⟩,rfl,rfl⟩,rfl,time,space,rfl⟩
  change ({done_ with heap:=out} : (interface P).machine.State)={done_ with heap:=ids.foldl (fun h a => h.erase a) u.heap}
  exact congrArg (fun (k : Storage) => ({done_ with heap:=k} : (interface P).machine.State)) alloc.erase.symm

theorem publish_stitched {I : Inputs} {base : Storage} (loc : Point→ℕ)
    (injective : Set.InjOn loc (upperVertices I.points)) (links : Incoming base I loc)
    (source : ∀ q∈I.visible,Nonempty (SourcePred base I loc q)) (pre arc post : List Point)
    (eq : I.visible=pre++arc++post) (s : Mem) (heap : s.heap=base)
    (cur : s.reg 0=Publish.encode loc (pre++arc).getLast?) (lo : s.reg 1=Publish.encode loc pre.getLast?)
    (hi : s.reg 3=Publish.encode loc post.head?) (zero : s.reg 19=.scalar 0) (nil_ : s.reg 5=.nil)
    (empty : s.reg 2=.nil) (live : ∀ q∈I.visible,loc q∈base.keys) :
    let l := pre.getLast?.map loc
    let r := post.head?.map loc
    let patch := applyEdits base (stitch l r (arc.map loc))
    ∃ res : CallResult (interface publish).machine.State,
      (interface publish).evaluates (publish.state publish.first s) res ∧ res.output=arc.map loc ∧
      res.time≤publishCost arc.length ∧ res.peak≤s.size+arc.length ∧ res.state.heap=patch := by
  exact publication loc injective links source pre arc post eq s heap cur lo hi zero nil_ empty live publish s _ _ (fun _ h => h)

end DCH.Merger.Physical.BridgeCode
